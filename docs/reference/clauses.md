---
title: Clauses and matching
---

A clause `f p => e` gives the result. A clause `f p <= rule` changes the
goal instead, and the clauses indented below it prove the new goals. Each
of those clauses lists all the arguments again, in their new form. You can
leave out the name `f`:

| Rule                         |                                                                                                                                       |
| ---------------------------- | ------------------------------------------------------------------------------------------------------------------------------------- |
| `elim e …`                   | matches on `e`, and on any other values after it                                                                                      |
| `elim e in p`                | matches on a single `e`, and in each case `p` proves that `e` equals the value it has there                                          |
| `intro`                      | introduces one more argument                                                                                                          |
| `split`                      | builds a pair or a record, with a clause for each part or field                                                                       |
| `unfolding a b`, `folding a` | allows or stops the unfolding of [`opaque`](definitions.md#opaque-definitions) definitions in the clauses below                                                            |
| `open N`                     | opens a [namespace](modules.md#namespaces)                                                                                                                     |
| `box`                        | builds the goal as the lid of a [box](boxes.md)                                                                                                   |
| any other term               | applies a lemma or an eliminator, with a clause for each remaining premise, as in `<= isProp-sigma` in [Lemmas](lemmas.md) |

```cute
open import Builtin.Path
open import Builtin.Nat

open ℕ

minimum : ℕ → ℕ → ℕ
minimum m n <= elim m
  zero n => zero
  (suc k) n <= elim n
    (suc k) zero => zero
    (suc k) (suc l) => suc (minimum k l)
```

Pattern matching on several constructors needs a rule such as `elim`.
Without a rule, a clause can only use patterns for types with exactly one
constructor, such as pairs and `⋆`. This is also true inside a pair:

```cute
swap : ℕ × ℕ → ℕ × ℕ
swap (a , b) => b , a

pred-or-second : ℕ × ℕ → ℕ
pred-or-second p <= elim p
  (zero , b) => b
  (suc a , b) => a
```

```cute
#refuse
  before : ℕ → ℕ
  before zero => 0
  before (suc n) => n
```

```
error[C0403]: patterns can only tell cases apart below a rule such as elim
  help: begin with
    before n <= elim n
  and indent the clauses below it
```

For a type without constructors, `absurd e <= elim e` is a complete
definition, without any clauses below it.

## Matching on computed values

When you match on an argument, its pattern replaces the argument in the
clauses. You can also match on something that is not an argument of the
clause: a computed value, or a parameter to the left of the colon. Its
pattern then comes after all the arguments and a `|`. The matched value is
replaced by the pattern in the goal and in the types of the arguments:

```cute
open import Builtin.Bool
open import Builtin.Empty
open import Builtin.Unit

isTrue-to-path : (f : ℕ → Bool) (n : ℕ) → isTrue (f n) → f n ≡ true
isTrue-to-path f n p <= elim (f n)
  f n p | true => refl
  f n p | false => absurd p
```

In the `false` case, the goal is `false ≡ true` and `p` is an element of
`isTrue false`, which is empty. If this replacement would make the type of
an argument ill-formed, the types of all arguments stay unchanged. An
argument that was introduced by `intro` also comes before the `|`:
`x | zero => …`.

You can match on several values at once. This is the same as nesting one
`elim` inside the clauses of another:

```cute
distance : ℕ → ℕ → ℕ
distance m n <= elim m n
  zero zero => 0
  zero (suc l) => suc l
  (suc k) zero => suc k
  (suc k) (suc l) => distance k l
```

Only the clauses that distinguish the cases of a later value split on it.
Each value that is not an argument has its own `|` in the clauses, in the
same order as in the rule.

The values after `elim` are written like the arguments of a function, so a
computed value needs brackets: `elim (f n)`, `elim (m ℕ.≤? n)`,
`elim (f n) m`. Without them, `elim f n` would match on `f` itself, which
is an error.

`elim (f n)` replaces `f n` by `true` or `false`, but it does not record
that `f n` had this value. If a proof needs that fact, add `in p`. Then `p`
is a proof of `f n ≡ true` in the first case, and of `f n ≡ false` in the
second. Below, `use` needs such a proof. You can use `in` only when `elim`
has a single value:

```cute
when-true (f : ℕ → Bool) (use : (n : ℕ) → f n ≡ true → ℕ) (n : ℕ) : ℕ
when-true <= elim (f n) in p
  | true => use n p
  | false => 0
```

There is no pattern matching inside an expression. Use a rule, or a local
definition after [`where`](#local-definitions).

`=` is used only in `let` and in the faces of a box.

## Building pairs

To build a pair, write one clause for `.1` and one for `.2`. You can do
this below `split` or directly, and more arguments can follow:

```cute
halves : ℕ → ℕ × ℕ
halves n <= elim n
  zero => 0 , 0
  (suc n) .1 => suc (halves n).2
  (suc n) .2 => (halves n).1

with-adder (n : ℕ) : ℕ × (ℕ → ℕ)
with-adder <= split
  .1 => n
  .2 k => k + n
```

The type of `.2` can depend on the first part. In that type, the first part
is the value that you gave for `.1`.

## Local definitions

`where` adds definitions that only one clause uses. A local definition has
a type and clauses like any other definition. It can take arguments, use
rules and call itself. The arguments of the clause and the local
definitions above it are in scope:

```cute
open import Builtin.List

reverse {A : Type ℓ} (xs : List A) : List A
reverse => onto xs nil
  where
    onto : List A → List A → List A
    onto xs done <= elim xs
      nil done => done
      (x ∷ rest) done => onto rest (x ∷ done)
```

Local definitions begin on the line below `where`.

To share local definitions between all the clauses of a rule, put `where`
after the last clause, in the same column as the clauses. They can use the
arguments of the definition, but not the variables of a single clause. In a
recursive call that changes an argument, they use the changed argument.

```cute
scaled (n by : ℕ) : ℕ
scaled <= elim n
  | zero => 0
  | suc k => step (scaled k by)
  where
    step : ℕ → ℕ
    step m => m + by
```

A local definition can call the outer function, but only on a smaller
argument, like any other recursive call.

## Recursion

Clauses compile to eliminators, so every definition terminates. A recursive
call must be on a part of an argument, any number of constructors deep.

- If a recursive call goes more than one constructor deep, the arguments
  before the recursive one must stay the same. Such calls are not supported
  for higher inductive types, for types with indices, and for recursive
  arguments that are functions.
- Mutual and nested types are not supported directly. Write them as a
  single family over an index, as in
  [`Cute.Data.Rose`](https://0xfe-project.github.io/cute-std/api/cute/data/rose/).
