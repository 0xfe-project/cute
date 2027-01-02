---
title: Functions of C
---

The proofs so far were about functions written in cute. You can also prove
things about functions written in C, without translating them. cute does not
read the code of a C function, but only its contract. This is a comment that
says what the function requires from its caller and what it guarantees in
return. Based on the contracts, you can prove that a sequence of calls is
correct. This page does so for a sequence of two calls.

## A contract

Contracts are written in [ACSL](https://frama-c.com/html/acsl.html),
the language of the C checker [Frama-C](https://frama-c.com/). The
following one is in
[`examples/Contracts/bounds.h`](examples/Contracts/bounds.h):

```c
/*@
    requires low <= high;
    assigns \nothing;
    ensures low <= \result <= high;
    ensures low <= x <= high ==> \result == x;
*/
int32_t clamp(int32_t x, int32_t low, int32_t high);
```

The caller must make sure that `low <= high`. In return, `clamp` guarantees
three things: it does not write to memory, its result is between `low` and
`high`, and if `x` was already between them, the result is `x`.

The same header declares a second function, `clamp_sooner`. It takes two
numbers `x` and `y`, and only guarantees that its result is between `low`
and `high`:

```c
/*@
    requires low <= high;
    assigns \nothing;
    ensures low <= \result <= high;
*/
int32_t clamp_sooner(int32_t x, int32_t y, int32_t low, int32_t high);
```

## Calls

Suppose that we want to implement `clamp_sooner` with two calls of `clamp`.
The first call clamps `x`. The second clamps `y`, with the result of the
first call as its lower bound. In cute, `import Contracts.Bounds` reads the
header, and we describe the two calls like this:

```cute
open import Builtin.Path
open import Builtin.Int
open import Builtin.Integer
open import Cute.Reasoning.Linear
open import Builtin.Contract
open import Contracts.Bounds

sooner : Arguments clamp_sooner → Steps (Returned clamp_sooner)
sooner (x , y , low , high) =>
  call clamp (x , low , high) (λ once →
    call clamp (y , once , high) (λ twice → give twice))
```

`once` and `twice` are the results of the two calls, and `give` returns the
second one.

## The proof

We have to prove three things: that each of the two calls satisfies the
requirements of `clamp`, and that the final result satisfies the guarantee
of `clamp_sooner`. The type `Fits clamp_sooner sooner` states all of this,
and here is the proof:

```cute
sooner-fits : Fits clamp_sooner sooner
sooner-fits a l m typed given =>
  (linear given
   , λ once (_ , first , _) →
       (linear (given , first)
        , λ twice (_ , second , _) → ((λ b i outside → refl) , linear (given , first , second))))
```

The first arguments are the arguments `a` of `clamp_sooner`, the layout `l`
and the content `m` of the memory, and a proof `typed` that the two match.
This proof does not use them. The last argument, `given`, is what
`clamp_sooner` requires from its caller: `low ≤ high`. The function
[`linear`](https://0xfe-project.github.io/cute-std/reference/reasoning/#linear-arithmetic) proves an inequality
from other inequalities. The proof uses it three times:

1. The first call requires `low ≤ high`, which is exactly `given`.
2. The first call guarantees `first`: `once` is between `low` and `high`.
   The second call requires `once ≤ high`, which is part of `first`.
3. The second call guarantees `second`: `twice` is between `once` and
   `high`. Since `once` is at least `low`, `twice` is too. So the result is
   between `low` and `high`, as `clamp_sooner` guarantees.

The `refl` near the end proves that `clamp_sooner` does not change the
memory.

## What it rests on

cute never reads the bodies of the C functions, so the proof is only valid
if the functions satisfy their contracts. `cute check` lists the contracts
that a file relies on:

```text
examples/Compose.ct rests on these contracts, whose bodies are not read:
  clamp, examples/Contracts/bounds.h:12
```

To check that `clamp` itself satisfies its contract, you need another tool,
such as Frama-C.

[`examples/Compose.ct`](examples/Compose.ct) contains this proof and a
longer one, about a function that writes to memory.
[Contracts](../reference/contracts.md) describes all the rules, including
those for functions written in heff.
