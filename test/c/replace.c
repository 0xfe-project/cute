#include <stdio.h>
#include <stdlib.h>
#include "replace.h"
int main(void)
{
  srand(7);
  for (int round = 0; round < 100000; round++) {
    int64_t n = rand() % 9;
    int64_t *cells = calloc((size_t)n, sizeof(int64_t));
    int64_t *before = calloc((size_t)n, sizeof(int64_t));
    int64_t next = -5;
    for (int64_t i = 0; i < n; i++) { next += rand() % 3; before[i] = cells[i] = next; }
    int64_t key = rand() % 24 - 7;
    int64_t at = replace(cells, n, key, 100);
    int present = 0;
    for (int64_t i = 0; i < n; i++) present |= before[i] == key;
    if (at >= n || (at >= 0) != present || (at >= 0 && before[at] != key)) return 1;
    for (int64_t i = 0; i < n; i++)
      if (cells[i] != (i == at ? 100 : before[i])) return 1;
    free(cells);
    free(before);
  }
  printf("replace holds\n");
  return 0;
}
