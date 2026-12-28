#include <stdio.h>
#include <stdlib.h>
#include "cap.h"
int main(void)
{
  srand(7);
  for (int64_t n = 0; n < 200; n++) {
    int64_t *cells = calloc((size_t)n, sizeof(int64_t));
    int64_t *before = calloc((size_t)n, sizeof(int64_t));
    int64_t top = rand() % 20 - 10;
    for (int64_t i = 0; i < n; i++) before[i] = cells[i] = rand() % 40 - 20;
    if (cap(cells, n, top) != n) return 1;
    for (int64_t i = 0; i < n; i++)
      if (cells[i] != (before[i] < top ? before[i] : top)) return 1;
    free(cells);
    free(before);
  }
  printf("cap holds\n");
  return 0;
}
