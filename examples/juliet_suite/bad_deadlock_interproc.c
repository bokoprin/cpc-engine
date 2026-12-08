typedef int mtx_t;
static mtx_t mA, mB;
void pthread_mutex_lock(mtx_t *m);
void pthread_mutex_unlock(mtx_t *m);
static void lock_b_helper(void) { pthread_mutex_lock(&mB); pthread_mutex_unlock(&mB); }
static void lock_a_helper(void) { pthread_mutex_lock(&mA); pthread_mutex_unlock(&mA); }
void bad_t1(void) { pthread_mutex_lock(&mA); lock_b_helper(); pthread_mutex_unlock(&mA); }
void bad_t2(void) { pthread_mutex_lock(&mB); lock_a_helper(); pthread_mutex_unlock(&mB); }
