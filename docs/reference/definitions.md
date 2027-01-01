---
title: Definitions
---

A definition has a name, a type and one or more clauses. If you are new to
cute, start with [A first proof](../tutorial/first-proof.md).

```cute
open import Builtin.Path
open import Builtin.Nat

constant {A B : Type ℓ} (a : A) : B → A
constant b => a
```

Parameters to the left of the colon are in scope in every clause, so the
clauses do not repeat them. A recursive call still has to pass them.

A definition can also be written with its type on the first line and all its
arguments in the clauses, as in `f : ℕ → ℕ` followed by `f n => n`. Arguments
in braces are implicit: cute infers them, and you can write `{A}` to give one
yourself. [Clauses](clauses.md) describes the part after the type.

A definition can use the definitions above it and itself, but not those below
it.

## Levels

A level that appears in a type, such as `ℓ`, becomes an implicit
parameter. You do not have to declare it, and you do not have to write it
when it can be inferred from the arguments. Below, `Map P P` infers both
of its levels from `P`. `Pointed` has no arguments to infer a level from,
so you write the level, just as in `Type ℓ`:

```cute
Pointed : Type (ℓ + 1)
Pointed => (A : Type ℓ) × A

Map (P : Pointed ℓ) (Q : Pointed ℓ') : Type (ℓ ⊔ ℓ')
Map => P.1 → Q.1

pointed-ℕ : Pointed 0
pointed-ℕ => (ℕ , 0)

identity (P : Pointed ℓ) : Map P P
identity p => p
```

- Explicit levels come directly after the name, in the order in which the
  type first mentions them. Write either all of them or none.
- A name that begins with `ℓ` is a level, and so are `(ℓ + 1)` and
  `(ℓ ⊔ ℓ')`.
- A numeral or `_` is read as a level in two cases: when the definition
  does not take any arguments, as in `Pointed 0`, and when it is next to
  another level, as in `Map ℓ 0 P Q`. Otherwise it is an ordinary
  argument.
- Messages show the levels of a name only when two types would look the
  same without them.

## Opaque definitions

cute replaces a definition by its body whenever that helps to compare two
terms. A definition that starts with `opaque` is not replaced, except below the
rule `unfolding`:

```cute
open ℕ

opaque twice (n : ℕ) : ℕ
twice => n + n

twice-suc : (n : ℕ) → twice (suc n) ≡ suc (n + suc n)
twice-suc n <= unfolding twice
  n => refl
```

This keeps goals short and can make checking faster. It affects only the
elaborator. The kernel can always unfold the definition.

## Other statements

| Statement                    |                                                                                           |
| ---------------------------- | ----------------------------------------------------------------------------------------- |
| `data T : Type ℓ where`      | defines a [type by its constructors](data.md)                                             |
| `record R : Type ℓ where`    | defines a type with named [fields](records.md)                                             |
| `include R as x`             | adds the fields of the record `R` to [another record](records.md#records-within-records)            |
| `postulate x : A`            | assumes `x` without a proof; `cute check` [reports what depends on it](trust.md#postulates) |
| `opaque f`                   | defines `f` so that it [unfolds only on request](#opaque-definitions)                                            |
| `#normal e`                  | prints the normal form of `e`, or an error if a definition it needs did not check         |
| `#write e to "FILE"`         | writes the string that `e` computes to into a file, relative to the current file          |
| `#extract fs as M to "FILE"` | writes the functions `fs` as the heff module `M`, relative to the current file            |
| `#refuse`                    | expects the block below it to fail, and prints the error                                  |
| `accelerate f operation`     | makes `f` use a built-in operation on numbers, once its equations are checked             |

`#normal` and `#refuse` are useful while you write, and to show in a file what
does and does not work:

```cute
#normal twice 21

#refuse
  wrong : 1 + 1 ≡ 3
  wrong => refl
```
