---
title: Reasoning
---

Ways to write a proof so that every row says where it is. Each kind of
statement has a module of its own under `Cute.Reasoning`; open those you use.

| Module | For | A row |
| --- | --- | --- |
| [`Path`](../api/Cute/Reasoning/Path.md) | `a ≡ b` | `a ≡⟨ p ⟩`, last `b ∎` |
| [`Equivalence`](../api/Cute/Reasoning/Equivalence.md) | `A ≃ B` | `A ≃⟨ e ⟩`, last `B ≃∎` |
| [`Order`](../api/Cute/Reasoning/Order.md) | `a ≤ b`, `a < b` of integers | `a ≤⟨ p ⟩`, `a <⟨ p ⟩`, last `b ≤∎` |
| [`Steps`](../api/Cute/Reasoning/Steps.md) | runs of any relation of one step | `a ⟶⟨ s ⟩`, `a ⟶*⟨ r ⟩`, last `b ⟶∎` |
| [`Goal`](../api/Cute/Reasoning/Goal.md) | any goal | `A ▸⟨ s ⟩`, last `done` or a proof |
| [`Linear`](../api/Cute/Reasoning/Linear.md) | facts about integers | `linear p` in the rows of others, `use p` in those of `Goal` |

Chains of `≡` are in the [tutorial](../tutorial/holes.md#filling-it-in-steps), runs in
[`examples/SmallStep.ct`](https://github.com/0xfe-project/cute/blob/main/examples/SmallStep.ct).

## Order

```cute
open import Cute.Data.Int
open import Cute.Data.Integer
open import Cute.Reasoning.Linear
open import Cute.Reasoning.Order

open ℤ

add-one-below (low mid high : ℤ) (p : low ≤ mid) (q : mid < high) : low + 1 < high + 1
add-one-below =>
  low + 1  ≤⟨ linear p ⟩
  mid + 1  <⟨ linear q ⟩
  high + 1 ≤∎
```

A chain shows `<` where one of its rows is `<`, and `≤` where none is.

## Goals

Here a row says what is still to be shown:

```cute
one-below (low mid high : ℤ) (p : low ≤ mid) (q : mid < high) : low + 1 ≤ high
one-below =>
  low + 1 ≤ high ▸⟨ use p ⟩
  mid + 1 ≤ high ▸⟨ use q ⟩
  done
```

The rows are not equal, so this is no chain of `≡`: the second is enough for
the first, but does not follow from it. `use p` is a step wherever `linear`
finds the row above from `p` and the row below. The others are for any goal:

| Step | From | Goes |
| --- | --- | --- |
| `rw P p` | `p : a ≡ b` | from `P a` to `P b` |
| `equal-goals p` | `p : A ≡ B` | from `A` to `B` |
| `enough f` | `f : B → A` | from `A` to `B` |

`rw` puts one side of an equation for the other, and `◌` says where:

```cute
rewritten (x y z : ℤ) (p : x ≡ y) (q : y < z) : x + 1 ≤ z
rewritten =>
  x + 1 ≤ z ▸⟨ rw (◌ + 1 ≤ z) p ⟩
  y + 1 ≤ z ▸⟨ use q ⟩
  done
```

It is `equal-goals (ap P p)`. For more than one place, write
`rw (λ n → n + n ≤ z) p`.

## Linear arithmetic

`linear h` proves over the integers that numbers are `≤`, `<`, `≡` or not
equal, and pairs of such facts. It uses what it is given: one fact `h`,
several as in `linear (h1 , h2)`, or none as in `linear ⋆`. It does not look
for facts in scope.

```cute
open import Cute.Path
open import Cute.Data.Int
open import Cute.Data.Integer
open import Cute.Reasoning.Linear

open ℤ

suc-below (x y : ℤ) (below : x < y) : x + 1 ≤ y
suc-below => linear below

through-middle : (x y z : ℤ) → x ≤ y → y ≤ z → x ≤ z × x ≤ z + 1
through-middle => λ x y z low high → linear (low , high)
```

`linear` is an ordinary function, in
[`Cute.Reasoning.Linear`](../api/Cute/Reasoning/Linear.md):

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

### Contradictions, messages and limits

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
