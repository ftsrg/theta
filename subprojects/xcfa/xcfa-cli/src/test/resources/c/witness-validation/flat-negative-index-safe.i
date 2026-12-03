// Under flat addressing, `b[-1]` steps back to the cell `b++` passed, not past the address space.
extern void *malloc(unsigned int size);
extern void free(void *ptr);

int main(void) {
    int *b = malloc(2 * sizeof(int));
    if (!b) return 0;
    *b++ = 0;
    if (b[-1]) {
        return 0;
    }
    b--;
    free(b);
    return 0;
}
