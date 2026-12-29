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

## One fact at a time

After `<=`, `by p` takes one fact away from the goal and leaves the rest, with
what stands on both sides taken away:

```cute
less (low mid high : ℤ) (p : low ≤ mid) (q : mid < high) : low + 1 ≤ high
less <= by p
  .rest <= by q
```

After `by p`, `mid + 1 ≤ high` is left. After `by q` nothing is, so no clause
follows. A clause that is missing is asked for with what is left, and a goal
like `1 ≤ 0` says that the facts do not suffice. `.rest => linear q` shows
what is left at once.

A fact is used once: for `2 * x ≤ 2 * y` from `x ≤ y`, write `by p` twice.
Whatever needs rounding is for `linear`. `by` stands after `<=`, not within an
expression.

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
