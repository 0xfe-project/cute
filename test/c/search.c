#include <stdio.h>
#include <stdlib.h>
#include "search.h"
int main(void)
{
  srand(7);
  for (int round = 0; round < 200000; round++) {
    int64_t n = rand() % 9;
    int64_t *xs = malloc(sizeof(int64_t) * (size_t)n);
    int64_t at = -5;
    for (int64_t i = 0; i < n; i++) { at += rand() % 3; xs[i] = at; }
    int64_t key = rand() % 24 - 7;
    int64_t found = search(xs, n, key);
    int present = 0;
    for (int64_t i = 0; i < n; i++) present |= xs[i] == key;
    if (found >= n || (found >= 0) != present || (found >= 0 && xs[found] != key)) {
      printf("search broken at round %d\n", round);
      return 1;
    }
    free(xs);
  }
  printf("search holds\n");
  return 0;
}
