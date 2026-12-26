#include "greatest.h"

#include <stdio.h>

int main(void)
{
  uint32_t seed = 1;
  for (int run = 0; run < 200000; run++) {
    int32_t numbers[8];
    seed = seed * 1103515245u + 12345u;
    uint64_t length = 1 + (seed >> 16) % 8;
    uint64_t upto = 1 + (seed >> 20) % length;
    int32_t expected = INT32_MIN;
    for (uint64_t i = 0; i < length; i++) {
      seed = seed * 1103515245u + 12345u;
      numbers[i] = (int32_t)(seed >> 16) - 32768;
      if (i < upto && numbers[i] > expected) expected = numbers[i];
    }
    if (greatest(upto, numbers, length) != expected) return 1;
  }
  puts("greatest holds");
  return 0;
}
