#include "cJSON.h"
#include <stdio.h>
#include <stdlib.h>
static int alloc_count=0, free_count=0;
static void *track_alloc(size_t s){++alloc_count; return malloc(s);}
static void track_free(void *p){++free_count; free(p);}
int main(void){
    cJSON_Hooks h={track_alloc,track_free};
    cJSON_InitHooks(&h);
    void *p=cJSON_malloc(32);
    if(!p) return 2;
    cJSON_free(p);
    printf("custom alloc=%d free=%d\n",alloc_count,free_count);
    return alloc_count!=1 || free_count!=1;
}
