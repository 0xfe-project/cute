---
title: Functions of C
---

cute reads the contracts of C functions, and proves that calls to them
fit together. The contracts are written in ACSL, as Frama-C reads them.
Part of [`examples/Contracts/bounds.h`](examples/Contracts/bounds.h):

```c
/*@
    requires low <= high;
    assigns \nothing;
    ensures low <= \result <= high;
    ensures low <= x <= high ==> \result == x;
*/
int32_t clamp(int32_t x, int32_t low, int32_t high);
```

`import Contracts.Bounds` reads the header. Each function becomes a
`Contract` of its name.

## Calls

`clamp_sooner` in the same header takes two numbers, and promises a
result between `low` and `high`. Here is a body for it as the calls it
makes:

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

`Fits` says that each call meets the `requires` of what it calls, and
that the results give the `ensures` of the whole:

```cute
sooner-fits : Fits clamp_sooner sooner
sooner-fits a l m typed given =>
  (linear given
   , λ once (_ , first , _) →
       (linear (given , first)
        , λ twice (_ , second , _) → ((λ b i outside → refl) , linear (given , first , second))))
```

The proof has a step for each call. `given` is what the caller promises,
and `first` and `second` are the bounds that the two calls ensure. What is
left is about numbers, which [`linear`](../reference/reasoning.md#linear-arithmetic) proves: the
second call needs `once ≤ high`, which `first` says. No memory is written,
so `refl` shows that it stays as it was.

## What it rests on

The bodies of the C functions are not read. `cute check` lists the
contracts a file believes:

```text
examples/Compose.ct rests on these contracts, whose bodies are not read:
  clamp, examples/Contracts/bounds.h:12
```

[`examples/Compose.ct`](examples/Compose.ct) goes on to a function that
writes to memory. The rules are in
[Contracts](../reference/contracts.md).
