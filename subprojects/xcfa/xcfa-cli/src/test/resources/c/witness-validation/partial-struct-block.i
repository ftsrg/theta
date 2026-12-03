// A block holding only part of a struct: its leading members are accessible, the rest are not.
extern void *malloc(unsigned int size);
extern void abort(void);
extern void free(void *ptr);
struct A { char a; char b; char d; };

void *alloc(unsigned int size) {
    void *p = malloc(size);
    if (p == 0) abort();
    return p;
}

int main(void) {
    struct A *p = alloc(2);
    p->a = 1;
    p->d = 4;
    free(p);
    return 0;
}
