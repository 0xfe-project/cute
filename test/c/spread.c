#include "spread.h"

#include <stdio.h>

int main(void)
{
  uint32_t seed = 1;
  for (int run = 0; run < 200000; run++) {
    int32_t origin[8];
    int64_t target[8];
    seed = seed * 1103515245u + 12345u;
    uint64_t count = 1 + (seed >> 16) % 8;
    uint64_t room = (seed >> 20) % 9;
    int32_t greatest = INT32_MIN;
    for (uint64_t i = 0; i < count; i++) {
      seed = seed * 1103515245u + 12345u;
      origin[i] = (int32_t)(seed >> 16) - 32768;
      if (origin[i] > greatest) greatest = origin[i];
    }
    if (spread(count, room, origin, count, target, room) != greatest) return 1;
    for (uint64_t i = 0; i < room; i++)
      if (target[i] != greatest) return 1;
  }
  puts("spread holds");
  return 0;
}
