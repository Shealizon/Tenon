// A single request on an authenticated socketpair. Only emit status, the
// recognized response format and checked body bytes, never upstream headers.
#include <curl/curl.h>
#include <errno.h>
#include <poll.h>

static BOOL httpSend(int fd, const void *p, size_t n) {
    while (n) {
        ssize_t sent = send(fd, p, n, 0);
        if (sent < 0 && errno == EINTR) continue;
        if (sent <= 0) return NO;
        p = (const char *)p + sent;
        n -= sent;
    }
    return YES;
}

static BOOL httpHead(int fd, long status, BOOL stream) {
    char buf[180];
    int n = snprintf(buf, sizeof buf,
        "HTTP/1.1 %ld Response\r\nContent-Type: %s\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n",
        status, stream ? "text/event-stream" : "application/json");
    return httpSend(fd, buf, n);
}

static void httpError(int fd, long status) {
    if (httpHead(fd, status, NO)) httpSend(fd, "0\r\n\r\n", 5);
}

typedef struct {
    int fd;
    CURL *curl;
    NSData *key;
    NSMutableData *pending, *held;
    NSMutableDictionary *tails;
    long status;
    BOOL stream, started;
    size_t received;
} httpTransfer;

static BOOL httpFlush(httpTransfer *t, NSData *data) {
    if (!t->started) {
        t->started = YES;
        if (!httpHead(t->fd, t->status, t->stream)) return NO;
    }
    if (!data.length) return YES;
    char buf[32];
    int n = snprintf(buf, sizeof buf, "%zx\r\n", (size_t)data.length);
    return httpSend(t->fd, buf, n) && httpSend(t->fd, data.bytes, data.length) && httpSend(t->fd, "\r\n", 2);
}

static BOOL httpContains(NSData *data, NSData *key) {
    return [data rangeOfData:key options:0 range:NSMakeRange(0, data.length)].location != NSNotFound;
}

// Check decoded strings too (including JSON escapes). Streaming text may
// contain a key split across separate valid JSON deltas. Hold suspect frames
// until the next delta rules out the match.
static BOOL httpSafe(id obj, NSData *key, NSMutableDictionary *tails, NSString *field) {
    if ([obj isKindOfClass:NSString.class]) {
        NSData *part = [obj dataUsingEncoding:NSUTF8StringEncoding];
        if (!tails || !field) return !httpContains(part, key);
        NSMutableData *data = tails[field] ?: [NSMutableData data];
        [data appendData:part];
        if (httpContains(data, key)) return NO;
        for (NSUInteger n = MIN(data.length, key.length - 1); n; --n) {
            const char *suffix = (const char *)data.bytes + data.length - n;
            if (!memcmp(suffix, key.bytes, n)) {
                tails[field] = [NSMutableData dataWithBytes:suffix length:n];
                return YES;
            }
        }
        [tails removeObjectForKey:field];
    } else if ([obj isKindOfClass:NSArray.class]) {
        for (id item in obj) if (!httpSafe(item, key, tails, field)) return NO;
    } else if ([obj isKindOfClass:NSDictionary.class]) {
        for (NSString *name in obj) {
            if (!httpSafe(name, key, nil, nil)) return NO;
            BOOL delta = tails && [@[@"content", @"reasoning_content", @"reasoning", @"text", @"arguments"] containsObject:name];
            if (!httpSafe(obj[name], key, tails, delta ? name : nil)) return NO;
        }
    }
    return YES;
}

static BOOL httpJSON(NSData *data, NSData *key, NSMutableDictionary *tails) {
    if (httpContains(data, key)) return NO;
    id json = [NSJSONSerialization JSONObjectWithData:data options:0 error:nil];
    return [json isKindOfClass:NSDictionary.class] && httpSafe(json, key, tails, nil);
}

static BOOL httpLine(httpTransfer *t, NSData *line) {
    const char *s = line.bytes;
    if (line.length < 5 || memcmp(s, "data:", 5)) return YES;
    size_t a = 5, b = line.length;
    while (a < b && (s[a] == ' ' || s[a] == '\t')) a++;
    while (b > a && (s[b-1] == '\r' || s[b-1] == '\n' || s[b-1] == ' ')) b--;
    BOOL done = b - a == 6 && !memcmp(s + a, "[DONE]", 6);
    if (!done && !httpJSON([line subdataWithRange:NSMakeRange(a, b - a)], t->key, t->tails)) return NO;
    [t->held appendData:line];
    [t->held appendBytes:"\n" length:1];
    if (t->tails.count && !done) return YES;
    if (!httpFlush(t, t->held)) return NO;
    t->held.length = 0;
    return YES;
}

static size_t httpReceive(char *bytes, size_t size, size_t count, void *ctx) {
    @autoreleasepool {
        httpTransfer *t = ctx;
        if (!t->status) {
            char *mime = NULL;
            curl_easy_getinfo(t->curl, CURLINFO_RESPONSE_CODE, &t->status);
            if (t->status < 200 || t->status >= 300) return 0;
            curl_easy_getinfo(t->curl, CURLINFO_CONTENT_TYPE, &mime);
            t->stream = mime && !strncasecmp(mime, "text/event-stream", 17) &&
                        (mime[17] == '\0' || mime[17] == ';' || mime[17] == ' ');
        }
        size_t n = size * count;
        t->received += n;
        if (t->received > (t->stream ? 64 : 8) * 1024 * 1024) return 0;
        const char *p = bytes, *end = bytes + n;
        while (p < end) {
            const char *nl = t->stream ? memchr(p, '\n', end - p) : NULL;
            const char *next = nl ? nl + 1 : end;
            [t->pending appendBytes:p length:next - p];
            if (t->pending.length > 8 * 1024 * 1024) return 0;
            if (nl) {
                if (!httpLine(t, t->pending)) return 0;
                t->pending.length = 0;
            }
            p = next;
        }
        return n;
    }
}

// SHUT_WR terminates the request. Only a hangup on the opposite half
// cancels the transfer. Bound cancellation latency even before first byte.
static CURLcode httpPerform(CURL *curl, int fd) {
    CURLM *multi = curl_multi_init();
    if (!multi) return CURLE_FAILED_INIT;
    CURLcode result = CURLE_ABORTED_BY_CALLBACK;
    struct pollfd peer = { fd, POLLOUT, 0 };
    int running, pending;
    if (curl_multi_add_handle(multi, curl) == CURLM_OK) {
        while (curl_multi_perform(multi, &running) == CURLM_OK) {
            if (!running) {
                CURLMsg *msg = curl_multi_info_read(multi, &pending);
                if (msg && msg->msg == CURLMSG_DONE) result = msg->data.result;
                break;
            }
            if (poll(&peer, 1, 0) > 0 && (peer.revents & (POLLHUP | POLLERR | POLLNVAL))) break;
            int ready = 0;
            if (curl_multi_wait(multi, NULL, 0, 75, &ready) != CURLM_OK) break;
            if (!ready) usleep(5000); // No descriptors during asynchronous DNS lookup.
        }
        curl_multi_remove_handle(multi, curl);
    }
    curl_multi_cleanup(multi);
    return result;
}

static void exchange(int fd, NSString *base, BOOL go, NSData *secret) {
    int one = 1;
    struct timeval limit = { 5, 0 };
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &limit, sizeof limit);
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &limit, sizeof limit);

    NSMutableData *req = [NSMutableData data];
    char buf[16384];
    for (;;) {
        ssize_t n = recv(fd, buf, sizeof buf, 0);
        if (!n) break;
        if (n < 0 && errno == EINTR) continue;
        if (n < 0 || req.length + n > 40 * 1024 * 1024) return;
        [req appendBytes:buf length:n];
    }
    const char *nl = memchr(req.bytes, '\n', MIN(req.length, 2048));
    if (!nl || !secret.length || secret.length > 4096 || httpContains(req, secret)) return httpError(fd, 400);
    for (NSUInteger i = 0; i < secret.length; i++) {
        unsigned char c = ((const unsigned char *)secret.bytes)[i];
        if (c < 33 || c > 126) return httpError(fd, 400);
    }
    NSUInteger split = nl - (const char *)req.bytes;
    id meta = [NSJSONSerialization JSONObjectWithData:[req subdataWithRange:NSMakeRange(0, split)] options:0 error:nil];
    if (![meta isKindOfClass:NSDictionary.class] || ![meta[@"timeout"] isKindOfClass:NSNumber.class]) return httpError(fd, 400);
    BOOL post = [meta[@"path"] isEqual:@"/chat/completions"];
    double timeout = [meta[@"timeout"] doubleValue];
    BOOL usage = go && [meta[@"path"] isEqual:@"/usage"];
    if ((!post && !usage && ![meta[@"path"] isEqual:@"/models"]) || !(timeout > 0 && timeout <= 86400)) return httpError(fd, 400);
    NSData *body = [req subdataWithRange:NSMakeRange(split+1, req.length-split-1)];
    if (post ? !httpJSON(body, secret, nil) : body.length != 0) return httpError(fd, 400);

    NSString *session = nil;
    if (go && post) {
        session = meta[@"session"];
        if (!session || [session isEqual:NSNull.null] || [session isEqual:@""]) session = NSUUID.UUID.UUIDString;
        if (![session isKindOfClass:NSString.class] || session.length > 128 ||
            [session rangeOfString:@"[^a-zA-Z0-9_-]" options:NSRegularExpressionSearch].location != NSNotFound ||
            !httpSafe(session, secret, nil, nil)) return httpError(fd, 400);
    }
    NSString *url = usage ? @"https://opencode.ai/inference/go/v1/usage" :
                    go && !post ? @"https://opencode.ai/inference/go/v1/models" : [base stringByAppendingString:meta[@"path"]];
    CURL *curl = curl_easy_init();
    if (!curl) return httpError(fd, 502);
    httpTransfer t = {.fd=fd, .curl=curl, .key=secret, .pending=[NSMutableData data],
                      .held=[NSMutableData data], .tails=[NSMutableDictionary dictionary]};
    char auth[4120] = "Authorization: Bearer ";
    memcpy(auth + strlen(auth), secret.bytes, secret.length);
    struct curl_slist *headers = curl_slist_append(NULL, auth);
    memset_s(auth, sizeof auth, 0, sizeof auth);
    struct curl_slist *h = headers ? curl_slist_append(headers, "Content-Type: application/json") : NULL;
    if (h && session) h = curl_slist_append(h, [@"x-opencode-session: " stringByAppendingString:session].UTF8String);
    CURLcode code = CURLE_FAILED_INIT;
    if (h && !curl_easy_setopt(curl, CURLOPT_URL, url.UTF8String) &&
        !curl_easy_setopt(curl, CURLOPT_PROTOCOLS, (long)(CURLPROTO_HTTP | CURLPROTO_HTTPS)) &&
        !curl_easy_setopt(curl, CURLOPT_PROXY, "") &&
        !curl_easy_setopt(curl, CURLOPT_FOLLOWLOCATION, 0L) &&
        !curl_easy_setopt(curl, CURLOPT_NOSIGNAL, 1L) &&
        !curl_easy_setopt(curl, CURLOPT_TIMEOUT_MS, MAX(1L, (long)(timeout * 1000))) &&
        !curl_easy_setopt(curl, CURLOPT_HTTPHEADER, headers) &&
        !curl_easy_setopt(curl, CURLOPT_WRITEFUNCTION, httpReceive) &&
        !curl_easy_setopt(curl, CURLOPT_WRITEDATA, &t) &&
        (!post || (!curl_easy_setopt(curl, CURLOPT_POSTFIELDSIZE, (long)body.length) &&
                   !curl_easy_setopt(curl, CURLOPT_POSTFIELDS, body.bytes)))) {
        code = httpPerform(curl, fd);
    }
    curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &t.status);
    curl_easy_cleanup(curl);
    if (headers) memset_s(headers->data, strlen(headers->data), 0, strlen(headers->data));
    curl_slist_free_all(headers);
    if (t.status >= 300 && t.status <= 599) return httpError(fd, t.status);
    BOOL ok = code == CURLE_OK && t.status >= 200 && t.status < 300;
    if (ok && t.stream && t.pending.length) {
        [t.pending appendBytes:"\n" length:1];
        ok = httpLine(&t, t.pending);
    }
    if (ok && !t.stream && t.pending.length) ok = httpJSON(t.pending, secret, nil);
    if (ok && httpFlush(&t, t.stream ? t.held : t.pending)) httpSend(fd, "0\r\n\r\n", 5);
    else if (!t.started) httpError(fd, code == CURLE_OPERATION_TIMEDOUT ? 408 : 502);
}
