#include <cstdint>
#include <cstdio>
#include <cinttypes>
// Exhaust all nonzero words of each 30-dimensional binary finger stabilizer
// subspace supplied on stdin. Gray-code updates change one generator at a time.
int main() {
  int spaces; if (scanf("%d", &spaces) != 1) return 1;
  for (int s = 0; s < spaces; ++s) {
    int k; if (scanf("%d", &k) != 1 || k < 1 || k > 30) return 2;
    uint64_t lo[30], hi[30];
    for (int j = 0; j < k; ++j)
      if (scanf("%" SCNu64 " %" SCNu64, &lo[j], &hi[j]) != 2) return 3;
    uint64_t a=0, b=0, ba=0, bb=0, bi=0;
    int best = 129;
    const uint64_t limit = uint64_t(1) << k;
    for (uint64_t i = 1; i < limit; ++i) {
      int j = __builtin_ctzll(i); a ^= lo[j]; b ^= hi[j];
      int w = __builtin_popcountll(a) + __builtin_popcountll(b);
      if (w < best) {best=w;ba=a;bb=b;bi=i^(i>>1);}
    }
    printf("space=%d words=%" PRIu64 " minimum_weight=%d coefficients=%" PRIu64 " word_low=%" PRIu64 " word_high=%" PRIu64 "\n",
           s,limit-1,best,bi,ba,bb);
    fflush(stdout);
  }
}
