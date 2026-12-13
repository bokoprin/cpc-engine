#include "http_parser.h"
static int complete;
static int on_complete(http_parser *p) { ++complete; return 0; }
static int on_begin(http_parser *p) { return 0; }
static int on_headers(http_parser *p) { return 0; }
static int on_body(http_parser *p, const char *s, size_t n) { return 0; }
static int on_url(http_parser *p, const char *s, size_t n) { return 0; }
static int on_field(http_parser *p, const char *s, size_t n) { return 0; }
static int on_value(http_parser *p, const char *s, size_t n) { return 0; }
int main(void) {
    http_parser p = {0};
    http_parser_settings s = {0};
    s.on_message_begin = on_begin;
    s.on_url = on_url;
    s.on_header_field = on_field;
    s.on_header_value = on_value;
    s.on_headers_complete = on_headers;
    s.on_body = on_body;
    s.on_message_complete = on_complete;
    http_parser_init(&p, HTTP_REQUEST);
    const char text[] = "POST /example HTTP/1.1\r\nHost: example.test\r\nContent-Length: 2\r\n\r\nok";
    size_t n = 0;
    for (; n < sizeof(text)-1; n++)
        if (http_parser_execute(&p, &s, text+n, 1) != 1) return 1;
    return complete != 1;
}
