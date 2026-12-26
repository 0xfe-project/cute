#include <stdio.h>
#include <stdlib.h>
#include "increment.h"
int main(void)
{
  for (uint64_t n = 0; n < 200; n++) {
    int64_t *cells = calloc(n, sizeof(int64_t));
    for (uint64_t i = 0; i < n; i++) cells[i] = (int64_t)i * 3 - 100;
    if (increment(n, cells, n) != n) return 1;
    for (uint64_t i = 0; i < n; i++)
      if (cells[i] != (int64_t)i * 3 - 99) return 1;
    free(cells);
  }
  printf("increment holds\n");
  return 0;
}
