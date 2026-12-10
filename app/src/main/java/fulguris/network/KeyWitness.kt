/*
 * KeyWitness support for Fulguris (CLM Labs research modification).
 * Licensed under the same terms as the surrounding Fulguris sources.
 *
 * Sites that publish an KeyWitness identity keep their ordinary TLS certificate; this browser
 * additionally requires that the certificate's key is the one the site's identity currently
 * authorises, confirmed by a quorum of independent witnesses. The certificate authority is not
 * relied on: a mis-issued certificate is refused, and a self-signed one that is bound is accepted.
 *
 * - Discovery: `_keywitness.<host>` DNS TXT record (Android 10+), or a host verified before (sticky).
 * - Proof: the site serves it at /.well-known/keywitness (witness-signed, so any channel will do).
 * - Decision: the Rust verifier, in-process via JNI (libkeywitnessverify.so). No helper process, no port.
 * - WebView cannot verify keys itself, so requests to KeyWitness hosts are fetched here over a
 *   connection whose key was verified, and handed to WebView. KeyWitness hosts fail closed.
 */

package fulguris.network

import android.content.Context
import android.net.DnsResolver
import android.os.Build
import android.os.CancellationSignal
import android.webkit.CookieManager
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import org.json.JSONObject
import timber.log.Timber
import java.io.ByteArrayInputStream
import java.io.File
import java.net.URL
import java.security.cert.X509Certificate
import java.util.Base64
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.CountDownLatch
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import javax.net.ssl.HttpsURLConnection
import javax.net.ssl.SSLContext
import javax.net.ssl.X509TrustManager

object KeyWitness {

    /** Latest verdict per host (JSON from the verifier). */
    val verified = ConcurrentHashMap<String, JSONObject>()

    private var appContext: Context? = null
    private var loaded = false
    private val classCache = ConcurrentHashMap<String, Pair<Long, Boolean>>()
    private val proofCache = ConcurrentHashMap<String, Pair<Long, String>>()
    private const val PREFS = "keywitness"
    private const val KNOWN = "known_hosts"

    @JvmStatic
    private external fun nativeVerify(request: String): String

    fun start(context: Context) {
        appContext = context.applicationContext
        try {
            System.loadLibrary("keywitnessverify")
            loaded = true
        } catch (e: Throwable) {
            Timber.e(e, "KeyWitness verifier library missing")
        }
        // Service workers fetch outside WebViewClient: route them through the same check.
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
            android.webkit.ServiceWorkerController.getInstance().setServiceWorkerClient(object : android.webkit.ServiceWorkerClient() {
                override fun shouldInterceptRequest(request: WebResourceRequest): WebResourceResponse? = intercept(request)
            })
        }
    }

    private fun trustFile(ctx: Context): String {
        val user = File(ctx.filesDir, "keywitness-trust.json")
        val bundled = File(ctx.filesDir, "keywitness-trust-bundled.json")
        if (user.exists()) return user.absolutePath
        if (!bundled.exists() || bundled.lastModified() < ctx.packageManager.getPackageInfo(ctx.packageName, 0).lastUpdateTime) {
            ctx.assets.open("keywitness/trust.json").use { i -> bundled.outputStream().use { i.copyTo(it) } }
        }
        return bundled.absolutePath
    }

    private fun known(ctx: Context): Set<String> =
        ctx.getSharedPreferences(PREFS, Context.MODE_PRIVATE).getStringSet(KNOWN, emptySet())!!

    private fun remember(ctx: Context, host: String) {
        val s = known(ctx).toMutableSet()
        if (s.add(host)) ctx.getSharedPreferences(PREFS, Context.MODE_PRIVATE).edit().putStringSet(KNOWN, s).apply()
    }

    /** Minimal DNS TXT lookup through the system resolver (honours Private DNS). */
    private fun hasTxt(host: String): Boolean {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q) return false
        val name = "_keywitness.$host"
        var answer: ByteArray? = null
        val done = CountDownLatch(1)
        val exec = Executors.newSingleThreadExecutor()
        try {
            DnsResolver.getInstance().rawQuery(null, name, DnsResolver.CLASS_IN, 16 /* TXT */, DnsResolver.FLAG_EMPTY, exec,
                CancellationSignal(), object : DnsResolver.Callback<ByteArray> {
                    override fun onAnswer(a: ByteArray, rcode: Int) { if (rcode == 0) answer = a; done.countDown() }
                    override fun onError(e: DnsResolver.DnsException) { done.countDown() }
                })
            done.await(3, TimeUnit.SECONDS)
        } finally {
            exec.shutdown()
        }
        // The TXT payload is plain ASCII; finding the version tag in the answer is sufficient here:
        // this only decides whether to verify, the verifier makes the security decision.
        return answer?.let { String(it, Charsets.ISO_8859_1).contains("keywitness1 id=") } ?: false
    }

    fun isKeyWitnessHost(ctx: Context, host: String): Boolean {
        if (known(ctx).contains(host)) return true
        classCache[host]?.let { (at, v) -> if (System.currentTimeMillis() - at < 5 * 60_000) return v }
        val v = try { hasTxt(host) } catch (e: Exception) { false }
        classCache[host] = System.currentTimeMillis() to v
        return v
    }

    /** Accepts any certificate: used only to fetch the self-authenticating proof. */
    private val anyCert = object : X509TrustManager {
        override fun checkClientTrusted(c: Array<X509Certificate>, a: String) {}
        override fun checkServerTrusted(c: Array<X509Certificate>, a: String) {}
        override fun getAcceptedIssuers(): Array<X509Certificate> = arrayOf()
    }

    private fun fetchProof(host: String): String {
        proofCache[host]?.let { (at, b) -> if (System.currentTimeMillis() - at < 20_000) return b }
        val c = URL("https://$host/.well-known/keywitness").openConnection() as HttpsURLConnection
        c.sslSocketFactory = SSLContext.getInstance("TLS").apply { init(null, arrayOf(anyCert), null) }.socketFactory
        c.setHostnameVerifier { _, _ -> true }
        c.connectTimeout = 5000
        c.readTimeout = 5000
        val b = if (c.responseCode == 200) c.inputStream.use { Base64.getEncoder().encodeToString(it.readBytes().take(256 * 1024).toByteArray()) } else ""
        proofCache[host] = System.currentTimeMillis() to b
        return b
    }

    /** Android's ordinary Web PKI result for this chain and host (multi-channel first contact). */
    private fun webpkiOk(chain: Array<X509Certificate>, authType: String, host: String): Boolean = try {
        val tmf = javax.net.ssl.TrustManagerFactory.getInstance(javax.net.ssl.TrustManagerFactory.getDefaultAlgorithm())
        tmf.init(null as java.security.KeyStore?)
        val tm = tmf.trustManagers.filterIsInstance<X509TrustManager>().first()
        tm.checkServerTrusted(chain, authType)
        // Name check against the leaf's DNS SANs (exact or single-label wildcard).
        (chain[0].subjectAlternativeNames ?: emptyList()).any { san ->
            val name = (san.getOrNull(1) as? String)?.lowercase() ?: return@any false
            san[0] == 2 && (name == host || (name.startsWith("*.") && host.substringAfter('.', "") == name.substring(2)))
        }
    } catch (e: Exception) {
        false
    }

    /** Verdict key: "host" for port 443, "host:port" otherwise. */
    fun originKey(uri: android.net.Uri): String {
        val h = uri.host?.lowercase() ?: ""
        return if (uri.port == -1 || uri.port == 443) h else "$h:${uri.port}"
    }

    private fun verify(ctx: Context, host: String, leaf: X509Certificate, webpki: Boolean, origin: String = host): JSONObject {
        if (!loaded) return JSONObject().put("ok", false).put("error", "verifier missing").put("explain", "The KeyWitness verifier is not installed.")
        val req = JSONObject()
            .put("host", host)
            .put("cert", Base64.getEncoder().encodeToString(leaf.encoded))
            .put("evidence", try { fetchProof(host) } catch (e: Exception) { "" })
            .put("trust", trustFile(ctx))
            .put("store", File(ctx.filesDir, "keywitness-state.json").absolutePath)
            .put("webpki_ok", webpki)
        val v = JSONObject(synchronized(this) { nativeVerify(req.toString()) })
        verified[origin] = v
        if (v.optBoolean("ok")) remember(ctx, host)
        return v
    }

    /** TrustManager for one KeyWitness host: the key must verify; the CA is irrelevant. */
    private class KeyTrust(val ctx: Context, val host: String, val origin: String = host) : X509TrustManager {
        var verdict: JSONObject? = null
        override fun checkClientTrusted(c: Array<X509Certificate>, a: String) = throw java.security.cert.CertificateException()
        override fun checkServerTrusted(chain: Array<X509Certificate>, authType: String) {
            val v = verify(ctx, host, chain[0], webpkiOk(chain, authType, host), origin)
            verdict = v
            if (!v.optBoolean("ok")) throw java.security.cert.CertificateException("KeyWitness: ${v.optString("error")}")
        }
        override fun getAcceptedIssuers(): Array<X509Certificate> = arrayOf()
    }

    private fun page(host: String, why: String): WebResourceResponse {
        val h = host.replace("<", "")
        val html = "<!doctype html><meta charset=utf-8><meta name=viewport content='width=device-width'>" +
            "<body style='font:16px system-ui;margin:2rem'><h2 style='color:#b00020'>$h could not be verified</h2><p>" +
            why.replace("<", "") + "</p><p>This site uses KeyWitness. It is never loaded without verification.</p>"
        return WebResourceResponse("text/html", "utf-8", 502, "Not verified", mapOf(), ByteArrayInputStream(html.toByteArray()))
    }

    /** A response for KeyWitness hosts (verified content or a refusal page), or null for every other site. */
    fun intercept(request: WebResourceRequest): WebResourceResponse? {
        val ctx = appContext ?: return null
        val url = request.url
        if (!"https".equals(url.scheme, ignoreCase = true)) return null
        val host = url.host?.lowercase() ?: return null
        // The identity covers the name on every port: a CA-valid impostor on another port is refused too.
        if (!isKeyWitnessHost(ctx, host)) return null
        // WebView does not expose request bodies: refuse rather than send them unverified.
        when (request.method.uppercase()) {
            "GET", "HEAD" -> {}
            else -> return page(host, "Sending forms to KeyWitness sites is not supported by this Android build yet.")
        }
        val trust = KeyTrust(ctx, host, originKey(url))
        return try {
            val c = URL(url.toString()).openConnection() as HttpsURLConnection
            c.sslSocketFactory = SSLContext.getInstance("TLS").apply { init(null, arrayOf(trust), null) }.socketFactory
            // Name binding is part of the KeyWitness check (the key must be authorised for this host).
            c.setHostnameVerifier { h, _ -> h.equals(host, ignoreCase = true) && trust.verdict?.optBoolean("ok") == true }
            c.requestMethod = request.method
            c.instanceFollowRedirects = false
            c.connectTimeout = 10000
            c.readTimeout = 30000
            request.requestHeaders?.forEach { (k, v) -> c.setRequestProperty(k, v) }
            CookieManager.getInstance().getCookie(url.toString())?.let { c.setRequestProperty("Cookie", it) }
            val code = c.responseCode
            c.headerFields["Set-Cookie"]?.filterNotNull()?.forEach { CookieManager.getInstance().setCookie(url.toString(), it) }
            val ct = c.contentType ?: "application/octet-stream"
            val mime = ct.substringBefore(';').trim()
            val charset = Regex("charset=([^;]+)", RegexOption.IGNORE_CASE).find(ct)?.groupValues?.get(1)?.trim() ?: "utf-8"
            val headers = mutableMapOf<String, String>()
            c.headerFields.forEach { (k, v) -> if (k != null && v.isNotEmpty() && !k.equals("Set-Cookie", true)) headers[k] = v.joinToString(", ") }
            val stream = if (code >= 400) c.errorStream ?: ByteArrayInputStream(ByteArray(0)) else c.inputStream
            val reason = c.responseMessage?.ifEmpty { null } ?: if (code < 400) "OK" else "Error"
            WebResourceResponse(mime, charset, code, reason, headers, stream)
        } catch (e: Exception) {
            val v = trust.verdict ?: verified[originKey(url)]
            Timber.w(e, "KeyWitness refused $url")
            page(host, v?.optString("explain")?.ifEmpty { null } ?: "The site could not be reached or verified.")
        }
    }
}

/** Lock-icon dialog for an KeyWitness-verified page: what was checked, and that no CA was used. */
fun showKeyWitnessDialogFor(activity: android.app.Activity, host: String) = activity.showKeyWitnessDialog(host)

fun android.app.Activity.showKeyWitnessDialog(host: String) {
    val v = KeyWitness.verified[host] ?: return
    val basis = when (v.optString("trust_basis")) {
        "first-contact" -> "first visit: identity confirmed by the witnesses AND the ordinary certificate system"
        "learned" -> "remembered identity (the certificate authority is not consulted)"
        "pinned" -> "built-in pin (the certificate authority is not consulted)"
        "transfer" -> "completed, witness-validated domain transfer"
        else -> v.optString("trust_basis")
    }
    val msg = if (v.optBoolean("ok")) {
        "This page was loaded over a connection whose key is the one this site's identity authorises, " +
            "confirmed by independent witnesses.\n\n" +
            "Identity: ${v.optString("identity").take(16)}…\n" +
            "Witness signatures: ${v.optInt("witnesses")} (3 required)\n" +
            "Server key: ${v.optString("key_kind")}\n" +
            "Proof age: ${v.optLong("evidence_age")} s\n" +
            "Basis: $basis\n\n" +
            "A different key for this name is refused, even if a certificate authority vouches for it."
    } else {
        "Refused: ${v.optString("explain")}\n(${v.optString("error")})"
    }
    android.app.AlertDialog.Builder(this)
        .setTitle(if (v.optBoolean("ok")) "KeyWitness verified: $host" else "KeyWitness refused: $host")
        .setMessage(msg)
        .setPositiveButton(android.R.string.ok, null)
        .show()
}
