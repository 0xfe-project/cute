---
title: Reading a goal back
---

Some lemmas work on a description of a goal instead of the goal itself. Such
a lemma describes goals as data `p`, and a function `meaning` turns `p` into
the actual term. The type of the lemma is then stated in terms of
`meaning xs p`. When you use the lemma, you do not write `p`: cute infers it
by running the clauses of `meaning` backwards on the goal. This is called
reading the goal back.

## Regrouping a product

As an example, take products in a monoid. Two products of the same factors in
the same order are equal, however they are bracketed and wherever units
occur. The data type `Product` describes such a product, and `meaning` turns a
description into an element of the monoid:

```cute
open import Builtin.Path
open import Builtin.Nat
open import Builtin.List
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

The next definitions list the factors of a product, and prove that every
product is equal to the product of that list:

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

Two products are therefore equal if they have the same list of factors. In
the example below, `refl` proves that they do:

```cute
regroup (M : Monoid ℓ) {xs : List (Element M)} {p q : Product} (h : factors p ≡ factors q)
  : meaning M xs p ≡ meaning M xs q
regroup => as-row M xs p ∙ ap (in-row M xs) h ∙ as-row M xs q ⁻¹

example (M : Monoid ℓ) (a b c d : Element M)
  : ((a · b) · unit M) · (c · d) ≡ a · ((b · c) · d)
example => regroup M refl
```

Here cute infers that `p` is
`both (both (both (factor 0) (factor 1)) one) (both (factor 2) (factor 3))`,
and that `xs` is `[ a , b , c , d ]`.

## The rule

cute reads back when it has to unify `meaning xs p` with a term, and nothing
else determines `p`. It compares the term with the right-hand side of each
clause of `meaning`:

- If exactly one clause matches, `p` starts with the constructor of that
  clause. Its arguments are then read back in the same way.
- If no clause matches, cute unfolds the definition at the head of the term
  and tries the clauses again.
- If two clauses match, cute reports an error that names both.
- The last clause is a fallback. cute only tries it after all other clauses
  have failed, even after unfolding. In the example this is `factor`, which
  accepts any element. If the element is already in `xs`, cute uses its
  position. Otherwise it adds the element to the end of `xs`.
- If the fallback does not match either, the message shows the term that
  could not be read.

## Conditions

A lemma can require a condition that is computed from the description. The
condition is an implicit argument, whose type is computed from `p`:

- If the type computes to `Unit`, cute fills in the argument.
- If it computes to [`Refused why`](../api/Builtin/Refusal.md), cute rejects the
  use of the lemma with the message `why`. The message is a list of `words`
  and `shown p`. `shown p` is printed as the term that `p` was read from.

To compute the condition, cute needs to know the plain arguments in the
description, such as `n` in `exactly n`. These must therefore be numerals or
other values without variables.

[`linear`](https://0xfe-project.github.io/cute-std/reference/reasoning/#linear-arithmetic) is implemented this way.
