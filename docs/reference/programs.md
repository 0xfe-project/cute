---
title: Verified programs
---

[`Cute.Program`](../api/Cute/Program.md) is a library for imperative
programs: variables that change, arrays written in place, loops, and a
`return` from anywhere. Its syntax is ordinary cute operators; cute
itself knows nothing of it. From
[`examples/Search.ct`](https://github.com/0xfe-project/cute/blob/main/examples/Search.ct):

```cute fragment
searching (V : Kind → Type 0) (xs : V (array int64)) (key : Term V int64) : Method V int64
searching =>
  requires sorted V xs
  ensures answer V xs key
  do
    var 0 as λ lo →
    var size xs as λ hi →
    while lo < hi
      invariant 0 ≤ lo and lo ≤ hi and hi ≤ size xs
        and (every λ k → 0 ≤ k and k < lo ⇒ xs ! k < key)
        and (every λ k → hi ≤ k and k < size xs ⇒ key < xs ! k)
      decreases hi - lo
    do
      var lo + (hi - lo) / 2 as λ mid →
      if xs ! mid < key then lo ≔ mid + 1
      else if key < xs ! mid then hi ≔ mid
      else return mid end end
    done ⨟
    return -1
```

- `requires` and `ensures` are the contract. `ensures` takes the result.
- `var e as λ x → …` is a variable that starts at `e`. `x ≔ e` changes
  it, and `xs ! i ≔ e` changes an array.
- `return` may stand anywhere, also inside a loop.
- `/` and `%` round toward 0, as in C: they mean `quot` and `rem`.
- `every λ k → …` in a contract is about all integers.
- `xs !old i` in a contract or an invariant is what `xs ! i` was when the
  method started, as in
  [`examples/Cap.ct`](https://github.com/0xfe-project/cute/blob/main/examples/Cap.ct).
  A program cannot read it.
- A loop states its `invariant` and what it `decreases`.
- `while p invariant i do c done` says nothing of `decreases`, and need
  not end, as in
  [`examples/Collatz.ct`](https://github.com/0xfe-project/cute/blob/main/examples/Collatz.ct).

## What is proven

`Verified ks r` is a method, its arguments `ks` and its result `r`, with
proofs of two things:

- `Meaningful`: the contract itself reads no array out of range and
  divides by no zero.
- `Correct`: started where `requires` holds, the method reads and writes
  in range, divides by no zero, keeps each number in its type, ends, and
  returns what `ensures` says.

The conditions are computed from the method, and `linear` settles most
of them. [`returns`](../api/Cute/Program/Verified.md) is the theorem
that they are enough: running the method gives a result, and `ensures`
holds of it. A method with a loop that need not end may instead still be
running, however long it is run; it never faults, and what it returns is
what it promises.

## Calls

A method calls another verified one with `call`, and gives a name to
what it returns. From
[`examples/Replace.ct`](https://github.com/0xfe-project/cute/blob/main/examples/Replace.ct):

```cute fragment
do
  call callable "search" search xs key as λ at →
  if 0 ≤ at then xs ! at ≔ what else skip end ⨟
  return at
```

- `"search"` is the name the other method is written to C under. The C of
  `replace` includes `search.h`.
- What is to be proved of a call is that `requires` of the other method
  holds, that the arguments are of their types, and that no array is
  given twice. What is known after it is `ensures`, and that arrays the
  other method does not write to are as they were.
- A method calls only those verified before it, so none calls itself.

## Writing C

[`Cute.Program.C`](../api/Cute/Program/C.md) turns a verified method
into the text of C, with its contract and invariants as ACSL. It is a
cute function like any other; `#write STRING to "FILE"` writes what it
computes to a file, beside the one that says so. From
[`examples/C.ct`](https://github.com/0xfe-project/cute/blob/main/examples/C.ct):

```cute fragment
searched : List String
searched => [ "xs" , "key" , "lo" , "hi" , "mid" ]

#write to-header "search" searched search to "c/search.h"
#write to-source "search" searched search to "c/search.c"
```

The list names the arguments and then the variables, outermost first; a
variable without a name gets one. The names are used as given: they have
to be names in C, and to differ.

```c
int64_t search(const int64_t *xs, int64_t xs_length, int64_t key)
{
  int64_t lo = INT64_C(0);
  int64_t hi = (int64_t)xs_length;
  /*@
    loop invariant (0 <= lo);
    …
    loop variant (hi - lo);
  */
  while (lo < hi) {
    int64_t mid = (lo + ((hi - lo) / INT64_C(2)));
    if (xs[mid] < key) {
      lo = (mid + INT64_C(1));
    } else {
      …
```

- An array comes with its length, as `xs` and `xs_length`. It is `const`
  where the method does not write to it. The caller sees to it that the
  length is right and that arrays do not overlap.
- That the C does what the method does is not proven. Frama-C proves the
  contract of the C again in CI, and the C is run under ASan and UBSan.
- Only files named to `cute check` write; those they import do not.
