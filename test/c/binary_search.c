#include <stdio.h>
#include <stdlib.h>
#include "binary_search.h"
int main(void)
{
  uint64_t runs = 0;
  srand(7);
  for (int round = 0; round < 200000; round++) {
    int32_t n = rand() % 9;
    int32_t *xs = malloc(sizeof(int32_t) * (size_t)(n + 1));
    int32_t at = -5;
    for (int32_t i = 0; i < n; i++) { at += rand() % 3; xs[i] = at; }
    int32_t *exactly = malloc(sizeof(int32_t) * (size_t)n);
    for (int32_t i = 0; i < n; i++) exactly[i] = xs[i];
    int32_t key = rand() % 24 - 7;
    int32_t found = binary_search(n, key, exactly, (uint64_t)n);
    int present = 0;
    for (int32_t i = 0; i < n; i++) present |= xs[i] == key;
    if (found >= n || (found >= 0) != present || (found >= 0 && xs[found] != key)) {
      printf("broken at round %d\n", round);
      return 1;
    }
    free(xs); free(exactly); runs++;
  }
  printf("%llu runs hold\n", (unsigned long long)runs);
  return 0;
}
