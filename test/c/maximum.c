#include "maximum.h"
#include <stdio.h>
#include <stdlib.h>

int main(void) {
  srand(1);
  for (int round = 0; round < 200000; round++) {
    uint64_t length = 1 + (uint64_t)(rand() % 9);
    int32_t *items = malloc(length * sizeof *items);
    int32_t expected = INT32_MIN;
    for (uint64_t i = 0; i < length; i++) {
      items[i] = rand() % 2 ? INT32_MIN + rand() % 3 : rand() - RAND_MAX / 2;
      if (items[i] > expected) expected = items[i];
    }
    if (maximum(length, items, length) != expected) return 1;
    free(items);
  }
  puts("maximum holds");
  return 0;
}
