// A narrowly scoped Keychain client. No public listener and no operation that exports a password.
#import <Foundation/Foundation.h>
#import <Security/Security.h>
#include <poll.h>
#include <arpa/inet.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>
#include <signal.h>
#include "credential_http.inc"

static const char service[] = "Tenon API";

static BOOL valid(NSString *s, NSString *regex) {
    return [s isKindOfClass:NSString.class] && s.length &&
        [s rangeOfString:regex options:NSRegularExpressionSearch].length == s.length;
}

static BOOL allowed(NSString *base, BOOL go) {
    if (go) return [base isEqual:@"https://opencode.ai/inference/go/openai/v1"];
    return valid(base, @"(https://([A-Za-z0-9._-]+|\\[[0-9A-Fa-f:]+\\])|http://(127(\\.[0-9]{1,3}){3}|localhost|\\[::1\\]))(:[0-9]+)?(/[A-Za-z0-9._~/-]*)?");
}

// A legacy item has no destination. Never silently let a config edit decide
// which host can receive it, even if the helper already has read access.
static BOOL confirm(NSString *base) {
    CFOptionFlags answer = 0;
    NSString *message = [@"仅允许将此旧版连接的密钥用于以下地址。请核对地址后再授权。\n" stringByAppendingString:base];
    return !CFUserNotificationDisplayAlert(60, kCFUserNotificationCautionAlertLevel, NULL, NULL, NULL,
        CFSTR("Tenon · 授权模型连接"), (__bridge CFStringRef)message, CFSTR("取消"), CFSTR("授权"),
        NULL, &answer) && answer == kCFUserNotificationAlternateResponse;
}

static OSStatus accessItem(NSDictionary *req, NSMutableData **result) {
    NSString *op = req[@"op"], *ref = req[@"ref"], *base = req[@"base"];
    if (!valid(ref, @"[0-9a-f]{32}") || !allowed(base, [req[@"go"] boolValue])) return errSecParam;
    NSData *dest = [base dataUsingEncoding:NSUTF8StringEncoding];
    SecKeychainAttribute attrs[] = {
        { kSecServiceItemAttr, sizeof(service)-1, (void *)service },
        { kSecAccountItemAttr, 32, (void *)ref.UTF8String },
        { kSecGenericItemAttr, (UInt32)dest.length, (void *)dest.bytes },
    };
    SecKeychainAttributeList all = {3, attrs}, binding = {1, &attrs[2]};
    if ([op isEqual:@"set"]) {
        NSString *value = req[@"key"];
        if (!valid(value, @"[!-~]{1,4096}")) return errSecParam;
        return SecKeychainItemCreateFromContent(kSecGenericPasswordItemClass, &all,
            (UInt32)value.length, value.UTF8String, NULL, NULL, NULL);
    }
    SecKeychainItemRef item = NULL;
    OSStatus rc = SecKeychainFindGenericPassword(NULL, sizeof(service)-1, service, 32,
                                               ref.UTF8String, NULL, NULL, &item);
    if (rc) return rc;
    SecKeychainAttribute current = {kSecGenericItemAttr, 0, NULL};
    SecKeychainAttributeList metadata = {1, &current};
    rc = SecKeychainItemCopyContent(item, NULL, &metadata, NULL, NULL);
    BOOL unbound = rc == errSecNoSuchAttr || (!rc && !current.length);
    BOOL matches = !rc && current.length == dest.length && !memcmp(current.data, dest.bytes, dest.length);
    if (!rc) SecKeychainItemFreeContent(&metadata, NULL);
    BOOL authorize = [op isEqual:@"authorize"];
    if (!matches && !(unbound && authorize && confirm(base))) {
        CFRelease(item);
        return errSecInteractionNotAllowed;
    }
    if (authorize && SecKeychainSetUserInteractionAllowed(true)) {
        CFRelease(item);
        return errSecAuthFailed;
    }
    void *bytes = NULL;
    UInt32 size = 0;
    rc = SecKeychainItemCopyContent(item, NULL, NULL, &size, &bytes);
    if (!rc) {
        if (unbound) rc = SecKeychainItemModifyAttributesAndData(item, &binding, 0, NULL);
        if (!rc && [op isEqual:@"delete"]) rc = SecKeychainItemDelete(item);
        if (!rc && [op isEqual:@"get"]) {
            if (!size || size > 4096 || memchr(bytes, '\r', size) || memchr(bytes, '\n', size)
                || memchr(bytes, 0, size)) rc = errSecParam;
            else *result = [NSMutableData dataWithBytes:bytes length:size];
        }
        memset_s(bytes, size, 0, size);
        SecKeychainItemFreeContent(NULL, bytes);
    }
    CFRelease(item);
    return rc;
}

// Each request gets a private socket. A replaced connections.json revokes the
// lease in every worker. Already submitted requests can finish independently.
static int nextSocket(void) {
    struct iovec iov;
    char byte, control[CMSG_SPACE(sizeof(int))];
    iov.iov_base = &byte;
    iov.iov_len = 1;
    struct msghdr msg = {.msg_iov = &iov, .msg_iovlen = 1,
                         .msg_control = control, .msg_controllen = sizeof(control)};
    if (recvmsg(0, &msg, 0) != 1 || (msg.msg_flags & MSG_CTRUNC)) return -1;
    struct cmsghdr *hdr = CMSG_FIRSTHDR(&msg);
    if (!hdr || hdr->cmsg_level != SOL_SOCKET || hdr->cmsg_type != SCM_RIGHTS ||
        hdr->cmsg_len != CMSG_LEN(sizeof(int))) return -1;
    int fd;
    memcpy(&fd, CMSG_DATA(hdr), sizeof(fd));
    return fd;
}

static void serve(NSDictionary *req, NSMutableData *secret) {
    int lease = [req[@"lease"] intValue];
    NSString *base = req[@"base"];
    BOOL go = [req[@"go"] boolValue];
    dispatch_group_t group = dispatch_group_create();
    struct pollfd input = {0, POLLIN, 0};
    struct stat info;
    double last = NSProcessInfo.processInfo.systemUptime;
    while (NSProcessInfo.processInfo.systemUptime - last < 120) {
        int ready = poll(&input, 1, 1000);
        if (ready < 0 || fstat(lease, &info) || !info.st_nlink) break;
        if (!ready) continue;
        int fd = nextSocket();
        if (fd < 0) break;
        last = NSProcessInfo.processInfo.systemUptime;
        dispatch_group_async(group, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
            @autoreleasepool { exchange(fd, base, go, secret); }
            close(fd);
        });
    }
    close(0);
    dispatch_group_wait(group, DISPATCH_TIME_FOREVER);
    memset_s(secret.mutableBytes, secret.length, 0, secret.length);
}

static NSDictionary *request(void) {
    uint32_t n;
    if (recv(0, &n, 4, MSG_WAITALL) != 4 || ntohl(n) > 32768) return nil;
    NSMutableData *data = [NSMutableData dataWithLength:ntohl(n)];
    if (recv(0, data.mutableBytes, data.length, MSG_WAITALL) != (ssize_t)data.length) return nil;
    id obj = [NSJSONSerialization JSONObjectWithData:data options:0 error:NULL];
    return [obj isKindOfClass:NSDictionary.class] ? obj : nil;
}

int main(void) {
    @autoreleasepool {
        struct rlimit noCore = {0, 0};
        setrlimit(RLIMIT_CORE, &noCore);
        signal(SIGPIPE, SIG_IGN);
        if (SecKeychainSetUserInteractionAllowed(false)) return 1;
        NSDictionary *req = request();
        NSMutableData *key = nil;
        OSStatus rc = accessItem(req, &key);
        if (key && curl_global_init(CURL_GLOBAL_DEFAULT) != CURLE_OK) return 1;
        char status = !rc ? 'Y' : rc == errSecItemNotFound ? 'M' : 'N';
        if (write(0, &status, 1) != 1) return 1;
        if (key) serve(req, key);
        return 0;
    }
}
