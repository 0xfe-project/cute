#include <stdio.h>
#include <stdlib.h>
#include "fill.h"
int main(void)
{
  for (int64_t n = 0; n < 200; n++) {
    int64_t *cells = calloc((size_t)n, sizeof(int64_t));
    if (fill(cells, n, -7) != n) return 1;
    for (int64_t i = 0; i < n; i++)
      if (cells[i] != -7) return 1;
    free(cells);
  }
  printf("fill holds\n");
  return 0;
}
