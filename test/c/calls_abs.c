#include "calls_abs.h"

#include <stdio.h>

int main(void)
{
  if (calls_abs(-3) != 7) return 1;
  puts("calls_abs holds");
  return 0;
}
