---
title: Linear arithmetic
---

`linear h` proves over the integers that numbers are `≤`, `<`, `≡` or not
equal, and pairs of such facts. It uses what it is given: one fact `h`,
several as in `linear (h1 , h2)`, or none as in `linear ⋆`. It does not look
for facts in scope.

```cute
open import Cute.Path
open import Cute.Data.Int
open import Cute.Data.Integer
open import Cute.Data.Linear

open ℤ

next (x y : ℤ) (below : x < y) : x + 1 ≤ y
next => linear below

between : (x y z : ℤ) → x ≤ y → y ≤ z → x ≤ z × x ≤ z + 1
between => λ x y z low high → linear (low , high)
```

`linear` is an ordinary function, in
[`Cute.Data.Linear`](../api/Cute/Data/Linear.md):

```cute fragment
linear {ns : List ℕ} {is : List ℤ} {given wanted : Claim} (h : claim ns is given)
  {follows : Follows divided given wanted}
  : claim ns is wanted
```

A `Claim` is a statement as data, and `claim` says what it states. cute
finds both claims by [reading them back](reading-back.md) through `claim`.
`Follows` then looks for the proof by computing, and is `Unit` if there is
one. A checker with a proof of its own rechecks what is found, so the search
is not trusted.

## Step by step

A proof can also be written as steps, each row saying what is still to be
shown:

```cute
steps (low mid high : ℤ) (p : low ≤ mid) (q : mid < high) : low + 1 ≤ high
steps =>
  low + 1 ≤ high ▸⟨ use p ⟩
  mid + 1 ≤ high ▸⟨ use q ⟩
  done
```

`use p` is a step wherever `linear` finds the row above from `p` and the row
below. Where it does not, the mistake is at that row. Any function `f : B → A`
is a step from `A` to `B`, as `enough f`; `▸` is in
[`Cute.Goal`](../api/Cute/Goal.md) and takes any goals, not only of numbers.

## Contradictions, messages and limits

A contradiction proves everything else: `absurd (linear h)`. A fact with
more beside it that is not about numbers is given by its parts, as `h.2`.

When it finds nothing it says what it had to show and what it used:

```text
what is given does not settle this by linear arithmetic
  to show
    x < y
  from
    x ≤ y
```

It also knows `a / k` and `a % k`, which round down, and `quot a k` and
`rem a k`, which round toward 0, where `k` is a positive numeral.

It rounds, but not completely: some facts that hold only over the
integers are not found. It multiplies only by numerals. It leaves out what
needs numbers of 300 digits or more, and says so when it then finds nothing.
