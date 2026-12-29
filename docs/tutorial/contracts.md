---
title: Functions of C
---

The proofs so far were about functions written in cute. You can also
prove things about C, without translating it. What cute reads is the
contract of each function: a comment that says what the function needs
from its caller and what it promises in return. From the contracts you
prove that a sequence of calls is correct.

## A contract

Contracts are written in ACSL, the language of the C checker Frama-C.
This one is in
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

The caller must make sure that `low <= high`. In return, `clamp` writes
to no memory, its result lies between `low` and `high`, and an `x` that
was already between them comes back unchanged.

The same header declares `clamp_sooner`, which takes two numbers `x` and
`y` and promises only a result between `low` and `high`:

```c
/*@
    requires low <= high;
    assigns \nothing;
    ensures low <= \result <= high;
*/
int32_t clamp_sooner(int32_t x, int32_t y, int32_t low, int32_t high);
```

## Calls

We want to implement `clamp_sooner` with two calls of `clamp`. The first
clamps `x`, and the second clamps `y` with that result as its lower
bound. `import Contracts.Bounds` reads the header, and the calls are
written so:

```cute
open import Cute.Path
open import Cute.Data.Int
open import Cute.Data.Integer
open import Cute.Reasoning.Linear
open import Cute.Contract
open import Contracts.Bounds

sooner : Arguments clamp_sooner → Steps (Returned clamp_sooner)
sooner (x , y , low , high) =>
  call clamp (x , low , high) (λ once →
    call clamp (y , once , high) (λ twice → give twice))
```

`once` and `twice` are the results of the two calls, and `give` returns
the last one.

## The proof

There are three things to show: that each of the two calls is allowed,
and that the final result keeps the promise of `clamp_sooner`.
`Fits clamp_sooner sooner` is the statement that says all of this:

```cute
sooner-fits : Fits clamp_sooner sooner
sooner-fits a l m typed given =>
  (linear given
   , λ once (_ , first , _) →
       (linear (given , first)
        , λ twice (_ , second , _) → ((λ b i outside → refl) , linear (given , first , second))))
```

`given` is what the caller of `clamp_sooner` guarantees, `low ≤ high`.
[`linear`](../reference/reasoning.md#linear-arithmetic) proves
inequalities from those it is handed. In order:

1. The first call needs `low ≤ high`, which is `given`.
2. It ensures `first`: `once` lies between `low` and `high`. The second
   call needs `once ≤ high`, and that is part of `first`.
3. The second call ensures `second`: `twice` lies between `once` and
   `high`. Since `once` is at least `low`, so is `twice`, and the
   promise is kept.

The `refl` near the end shows that memory is unchanged.

## What it rests on

cute never reads the bodies of the C functions, so the proof is only as
good as their contracts. `cute check` lists the ones a file relies on:

```text
examples/Compose.ct rests on these contracts, whose bodies are not read:
  clamp, examples/Contracts/bounds.h:12
```

Whether `clamp` keeps its contract is for a tool such as Frama-C to
check.

[`examples/Compose.ct`](examples/Compose.ct) goes on to a function that
writes to memory, and [Contracts](../reference/contracts.md) has all the
rules, including those for functions of heff.
