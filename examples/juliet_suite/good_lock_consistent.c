typedef int mtx_t;
static mtx_t mA, mB;
void pthread_mutex_lock(mtx_t *m);
void pthread_mutex_unlock(mtx_t *m);
void good_t1(void) { pthread_mutex_lock(&mA); pthread_mutex_lock(&mB); pthread_mutex_unlock(&mB); pthread_mutex_unlock(&mA); }
void good_t2(void) { pthread_mutex_lock(&mA); pthread_mutex_lock(&mB); pthread_mutex_unlock(&mB); pthread_mutex_unlock(&mA); }
