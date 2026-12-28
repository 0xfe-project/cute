#include <stdio.h>
#include "collatz.h"
int main(void)
{
  for (int64_t n = 1; n < 100000; n++)
    if (collatz(n) != 1) return 1;
  if (collatz(INT64_MAX) != 0) return 1;
  printf("collatz holds\n");
  return 0;
}
