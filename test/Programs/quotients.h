#include <stdint.h>

/*@ assigns \nothing; ensures \result == x / 2 + x % 2; */
int32_t in_c(int32_t x);
