#include "zlib.h"
#include <stdio.h>
#include <string.h>
static const unsigned char msg[] = "sample";
static unsigned char packed[1024],window[32768];
static unsigned len=0,inputs=0,outputs=0;
static unsigned feed(void *p, unsigned char **buf){
   *buf=packed; ++inputs; return len;
}
static int collect(void *p, unsigned char *buf, unsigned n){
   ++outputs; return !(n==sizeof(msg) && !memcmp(msg,buf,n));
}
int main(void){
   z_stream s={0};
   if(deflateInit2(&s,6,Z_DEFLATED,-15,8,Z_DEFAULT_STRATEGY)!=Z_OK) return 1;
   s.next_in=(Bytef*)msg; s.avail_in=sizeof(msg); s.next_out=packed; s.avail_out=sizeof(packed);
   if(deflate(&s,Z_FINISH)!=Z_STREAM_END) return 2;
   len=s.total_out;
   deflateEnd(&s);
   z_stream rd={0};
   if(inflateBackInit(&rd,15,window)!=Z_OK) return 3;
   int status=inflateBack(&rd,feed,0,collect,0);
   inflateBackEnd(&rd);
   printf("feed=%u collect=%u end=%d\n",inputs,outputs,status==Z_STREAM_END);
   return status!=Z_STREAM_END || !inputs || !outputs;
}
