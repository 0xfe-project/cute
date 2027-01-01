---
title: Records
---

A record type is a type with named fields. The type of a field can use the
fields before it:

```cute
open import Builtin.Path
open import Builtin.Nat

open ℕ

record Monoid ℓ : Type (ℓ + 1) where
  Element : Type ℓ
  ◌·◌ : Element → Element → Element
  unit : Element
  unit-left : (x : Element) → unit · x ≡ x

sums : Monoid 0
sums <= split
  .Element => ℕ
  .◌·◌ => ℕ.◌+◌
  .unit => 0
  .unit-left n => refl

unit-idempotent (open M : Monoid ℓ) : unit · unit ≡ unit
unit-idempotent => unit-left unit
```

## Types and levels

- `Monoid 0` is the type of monoids whose elements form a `Type 0`. The
  level is written because it cannot be inferred here. It can be inferred,
  and left out, after `include` and before `with [ .Element => ℕ ]`.
- Levels come after the name of the record, followed by the parameters:
  `record Over ℓ (A : Type ℓ) : Type ℓ where`. The fields can use only the
  levels that are listed there.
- `x y : A` declares two fields of the same type.
- A record can contain operator declarations such as
  `left ◌·◌ stronger than ◌≡◌`.

## Using a record

- `M.unit` is the field `unit` of `M`. Like `p.1`, it belongs to the
  term directly before it, so `f M.unit` means `f (M.unit)`. Fields can
  follow each other, as in `G.monoid.unit`, and can come after brackets, as
  in `(f x).unit`. A space before the dot is allowed; `cute fmt` removes it.
- The same field is available as a function, `Monoid.unit`.
- `(open M : Monoid ℓ)` takes an argument `M` and brings its fields into
  scope, including operators. You can then write `unit · x` instead of
  `M.◌·◌ (M.unit) x`, both in the rest of the type and in every clause.
- `open M in e` does the same for the expression `e` only. It also works for a
  monoid that is not an argument, as in `open sums in 2 · 3`.

## Building a record

- `<= split` needs a clause for each field, in any order. If the function
  takes arguments, they come before the field: `f x .unit => e`.
  The space is needed here, because `x` and `.unit` are two separate
  arguments of the clause.
- A path between two records consists of a path for each field:

```cute
record Point : Type 0 where
  x y : ℕ

same-point (p q : Point) (a : p.x ≡ q.x) (b : p.y ≡ q.y) : p ≡ q
same-point i <= split
  i .x => a i
  i .y => b i
```

## Records within records

`include` adds the fields of one record to another:

```cute
open import Builtin.Int
open import Builtin.Integer
open import Cute.Data.IntegerLaws

record Group ℓ : Type (ℓ + 1) where
  include Monoid as monoid
  inverse : Element → Element
  inverse-left : (x : Element) → inverse x · x ≡ unit

integers : Group 0
integers <= split
  .Element => ℤ
  .◌·◌ => ℤ.◌+◌
  .unit => 0
  .unit-left => zero-plus
  .inverse => ℤ.-◌
  .inverse-left => neg-plus

group-unit-idempotent (open G : Group ℓ) : unit · unit ≡ unit
group-unit-idempotent => unit-idempotent monoid
```

- Included fields behave like the other fields: `<= split` needs a clause
  for each of them, and `G.unit` accesses one.
- `as monoid` gives a name to the included record as a whole, so
  `G.monoid` is the monoid that consists of these fields. `<= split` does
  not need a clause for it. Without `as`, a group cannot be used directly
  as a monoid.
- An included operator keeps its precedence. To give the fields other
  names, write `renaming [ .◌·◌ => ◌+◌ , .unit => zero ]` before `as`. A
  renamed operator has the precedence of its new symbol.
- It is an error if two fields have the same name. Rename one of them, or
  give it a fixed value using `with`.

## Fields with a fixed value

`with` gives some fields of a record type a fixed value.
`Monoid with [ .Element => A ]` is the type of monoids whose elements are
`A`:

```cute
record Semiring ℓ : Type (ℓ + 1) where
  left ◌+◌ stronger than ◌≡◌
  left ◌*◌ stronger than ◌+◌ ◌≡◌
  include Monoid
    renaming [ .◌·◌ => ◌+◌ , .unit => zero , .unit-left => zero-left ]
    as additive
  include Monoid with [ .Element => Element ]
    renaming [ .◌·◌ => ◌*◌ , .unit => one , .unit-left => one-left ]
    as multiplicative
  distribute-left : (x y z : Element) → x * (y + z) ≡ x * y + x * z

products : Monoid with [ .Element => ℕ ]
products <= split
  .◌·◌ => ℕ.◌*◌
  .unit => 1
  .unit-left => add-zero

mixed {A : Type ℓ} (M N : Monoid with [ .Element => A ]) (x : A) : A
mixed => x M.· (x N.· x)
```

- `x M.· y` means `M.◌·◌ x y`, with the precedence of `·`. Here `M` can be an
  argument, a definition or a name bound by `let`.
- `M.Element` computes to `A`, so `<= split` needs clauses only for the
  other fields.
- You can use such an `M` where a `Monoid ℓ` is expected. In the other
  direction, you can use a monoid where such an `M` is expected if its
  `.Element` computes to `A`.
- If the type of a field depends on another field, you have to fix that one
  too. For example, you can fix `.unit` only together with `.Element`.
- Separate the fields with commas, and put brackets around a function or a
  pair: `[ .Element => A , .unit-left => (λ x → p x) ]`.
- `with` comes after the name of a record and its arguments. The values
  can use everything in the surrounding scope, but not the other fields of
  the record.

## When two records are equal

Two records are different types even if they have the same fields, and a
record type is different from the corresponding type of pairs. Every
element of a record type is equal to the one built from its fields.

Internally, a record is a nested pair. `<= unfolding Point` and `#normal`
show that pair. The kernel works only with these pairs, so it does not
distinguish two records with the same fields.
