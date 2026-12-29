---
title: Reading a goal back
---

A lemma can say what it shows through a function: `meaning xs p` in place
of any one goal. Where such a lemma is used, `p` is not written. cute finds
it by reading the goal back through the clauses of `meaning`.

## Regrouping a product

In every monoid two products of the same factors in the same order are
equal, whatever the brackets and units. `meaning` says which product a
`Product` stands for:

```cute
open import Cute.Path
open import Cute.Data.Nat
open import Cute.Data.List
open import Cute.Algebra.Monoid

data Product : Type 0 where
  one : Product
  both : (a b : Product) → Product
  factor : (k : ℕ) → Product

pick (M : Monoid ℓ) : List (Element M) → ℕ → Element M
pick xs k <= elim xs k
  nil k => unit M
  (x ∷ xs) zero => x
  (x ∷ xs) (suc k) => pick M xs k

meaning (M : Monoid ℓ) (xs : List (Element M)) : Product → Element M
meaning p <= elim p
  one => unit M
  (both a b) => meaning M xs a · meaning M xs b
  (factor k) => pick M xs k
```

The factors, one after the other, have the same product:

```cute
factors : Product → List ℕ
factors p <= elim p
  one => nil
  (both a b) => factors a ++ factors b
  (factor k) => k ∷ nil

in-row (M : Monoid ℓ) (xs : List (Element M)) : List ℕ → Element M
in-row ks <= elim ks
  nil => unit M
  (k ∷ ks) => pick M xs k · in-row M xs ks

row-joined (M : Monoid ℓ) (xs : List (Element M))
  : (js ks : List ℕ) → in-row M xs (js ++ ks) ≡ in-row M xs js · in-row M xs ks
row-joined js ks <= elim js
  nil ks => unit-left (in-row M xs ks) ⁻¹
  (j ∷ js) ks =>
    ap (pick M xs j ·◌) (row-joined M xs js ks)
      ∙ assoc (pick M xs j) (in-row M xs js) (in-row M xs ks) ⁻¹

as-row (M : Monoid ℓ) (xs : List (Element M))
  : (p : Product) → meaning M xs p ≡ in-row M xs (factors p)
as-row p <= elim p
  one => refl
  (both a b) =>
    ap (◌· meaning M xs b) (as-row M xs a) ∙ ap (in-row M xs (factors a) ·◌) (as-row M xs b)
      ∙ row-joined M xs (factors a) (factors b) ⁻¹
  (factor k) => unit-right (pick M xs k) ⁻¹
```

So it is enough that the factors are the same, which `refl` shows:

```cute
regroup (M : Monoid ℓ) {xs : List (Element M)} {p q : Product} (h : factors p ≡ factors q)
  : meaning M xs p ≡ meaning M xs q
regroup => as-row M xs p ∙ ap (in-row M xs) h ∙ as-row M xs q ⁻¹

example (M : Monoid ℓ) (a b c d : Element M)
  : ((a · b) · unit M) · (c · d) ≡ a · ((b · c) · d)
example => regroup M refl
```

Here `p` is found to be
`both (both (both (factor 0) (factor 1)) one) (both (factor 2) (factor 3))`,
and `xs` to be `[ a , b , c , d ]`.

## The rule

What stands on the other side of `meaning xs p` is compared with the right
side of each clause.

- If one clause fits, `p` is its constructor, and the parts are read the
  same way. If none fits, the definition at the head of what is read is
  unfolded, and the clauses are tried again.
- If two clauses fit, that is a mistake, and the message names both.
- The last clause is for what no other clause reads. It is tried when all
  the others have failed, also after unfolding. Above it is `factor`, which
  takes any element: one that is in `xs` already, or else a new one at its
  end.
- If nothing fits, the message says what could not be read.

This happens only when nothing else says what `p` is.

## When it does not hold

A lemma may have a condition that is computed from what was read, as a
hidden argument. If the condition comes out as `Unit`, cute fills it in.
If it comes out as [`Refused why`](../api/Cute/Refusal.md), the use is
refused with the message `why`: a list of `words` and of `shown p`, which
is printed as what `p` was read from.

A plain argument of a clause, such as `n` in `exactly n`, then has to be a
number or another value without variables, for the condition is computed
from it.

[`linear`](reasoning.md#linear-arithmetic) is made this way.
