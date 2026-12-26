#ifndef BOUNDS_H
#define BOUNDS_H

#include <stdint.h>

/*@
    requires low <= high;
    assigns \nothing;
    ensures low <= \result <= high;
    ensures low <= x <= high ==> \result == x;
*/
int32_t clamp(int32_t x, int32_t low, int32_t high);

/*@
    requires 0 < n;
    requires \valid_read(xs + (0 .. n - 1));
    assigns \nothing;
    ensures \forall integer i; 0 <= i < n ==> xs[i] <= \result;
    ensures \exists integer i; 0 <= i < n && xs[i] == \result;
*/
int32_t greatest(const int32_t *xs, int32_t n);

/*@
    requires 0 <= n;
    requires \valid(xs + (0 .. n - 1));
    assigns xs[0 .. n - 1];
    ensures \forall integer i; 0 <= i < n ==> xs[i] == value;
*/
void fill(int32_t *xs, int32_t n, int32_t value);

/*@
    requires 0 < n && low <= high;
    requires \valid(xs + (0 .. n - 1));
    assigns xs[0 .. n - 1];
    ensures low <= \result <= high;
    ensures \forall integer i; 0 <= i < n ==> xs[i] == \result;
    ensures (\forall integer i; 0 <= i < n ==> low <= \old(xs[i]) <= high) ==>
      \forall integer i; 0 <= i < n ==> \old(xs[i]) <= \result;
*/
int32_t level(int32_t *xs, int32_t n, int32_t low, int32_t high);

/*@
    requires low <= high;
    assigns \nothing;
    ensures low <= \result <= high;
*/
int32_t clamp_sooner(int32_t x, int32_t y, int32_t low, int32_t high);

#endif
