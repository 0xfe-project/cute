---
title: Syntax
---

This page describes how definitions, modules, proofs and types are written in
cute. If you are new to cute, start with [A first
proof](../tutorial/first-proof.md).

## Definitions

```cute
open import Builtin.Path
open import Builtin.Nat

constant {A B : Type ℓ} (a : A) : B → A
constant b => a
```

Parameters to the left of the colon are in scope in every clause, so the
clauses do not repeat them. A recursive call still has to pass them.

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

In expressions:

- `(x : A) × B` is a Σ type. `(a , b , c)` is a tuple, nested to the
  right, and `p.1` and `p.2` are the two parts of a pair. The middle of
  three is therefore `p.2.1`.
- `(e : A)` is a type annotation, `?name` is a hole, and `_` means "infer
  this".
- The type of a numeral depends on the expected type: `0` can be in ℕ or
  ℤ, and `-1` in ℤ. `# 3` works for any type with a constructor `#◌`. In
  the same way, `∧` and `∨` combine either points of `𝕀` or booleans.
- `"a\n"` is a `String` and `'a'` is a `Rune`. The escapes are those of
  heff; see [Strings](strings.md). A `'` starts a rune only at the
  beginning of a word, so `x'` is a name.
- `[ a , b , c ]` is `a ∷ b ∷ c ∷ nil`, and `[ ]` is `nil`. Both also work
  as patterns. The expected type can be any type with constructors `nil`
  and `◌∷◌`. Put brackets around an element that is a pair, and around a
  `λ` that is not the last element.
- Clauses, `let` and `λ` can match on tuples: `let (a , b , c) = e in`,
  `λ (x , y) → e`. In a `let` or a `λ`, each name is an abbreviation for
  that part of the tuple.
- Faces are written `[ i = 0 ↦ a | j = 1 ↦ b ]`.

Other statements:

| Statement                    |                                                                                           |
| ---------------------------- | ----------------------------------------------------------------------------------------- |
| `data T : Type ℓ where`      | defines a type by its constructors, which can include paths                               |
| `record R : Type ℓ where`    | defines a type with named [fields](#records)                                              |
| `include R as x`             | adds the fields of the record `R` to [another record](#records-within-records)            |
| `postulate x : A`            | assumes `x` without a proof; `cute check` [reports what depends on it](trust.md#postulates) |
| `opaque f`                   | defines `f` so that it unfolds only on request                                            |
| `#normal e`                  | prints the normal form of `e`, or an error if a definition it needs did not check         |
| `#write e to "FILE"`         | writes the string that `e` computes to into a file, relative to the current file          |
| `#extract fs as M to "FILE"` | writes the functions `fs` as the heff module `M`, relative to the current file            |
| `#refuse`                    | expects the block below it to fail, and prints the error                                  |
| `accelerate f operation`     | makes `f` use a built-in operation on numbers, once its equations are checked             |

## Operators

`◌` marks where the arguments of an operator go, as in `◌+◌`.

In an expression, `◌` stands for a missing argument and makes a function:
`(◌+ 1)` adds one, and `(p ◌)` applies `p`. The function normally covers
the nearest enclosing brackets. If a function does not fit there, it
covers the next enclosing brackets where one does. For example,
`ap (suc (suc ◌)) p` means `ap (λ x → suc (suc x)) p`, because `suc`
expects a number and not a function. Paths and `transp` work the same way:
`PathP (Vector A (e ◌)) v w` means `PathP (λ i → Vector A (e i)) v w`.

A function made by `◌` never extends beyond an enclosing `λ` or `let`, or
beyond brackets that contain a `◌` of their own.

You declare how strongly an operator binds by comparing it with other
operators, or with a named order:

```cute fragment
order addition
order multiplication stronger than addition

left ◌+◌ ◌-◌ in addition
left ◌*◌ in multiplication
right ◌∷◌ weaker than addition
```

- The relation is not transitive: `a` stronger than `b` and `b` stronger
  than `c` does not say anything about `a` and `c`.
- An expression that can be read in more than one way, or in none, is an
  error.
- `≡`, `×` and `→` are weaker than every other operator by default. An
  operator that you declare weaker than one of these three is also weaker
  than every other operator by default. To use it together with the
  remaining two, declare how it relates to them, as in
  `right ¬◌ weaker than ◌≡◌, stronger than ◌×◌ ◌→◌`.

- A precedence belongs to the symbol, not to one definition. If ℕ and ℤ both
  have `◌+◌`, what is declared for either of them applies to every `+`. If two
  declarations contradict each other, you only need brackets where an
  expression can be read in more than one way.
- Every operator of an imported module can be parsed, even if its namespace is
  not open. Which definition it means is decided like for any other name:
  `three : ℕ` can be defined by `three => 1 + 2`, because the type `ℕ` is known.

There are more examples in
[`test/Programs/Operators.ct`](test/Programs/Operators.ct) and
[`test/Programs/OperatorsByType.ct`](test/Programs/OperatorsByType.ct).

## Modules

`open import Builtin.Nat` loads the file `Builtin/Nat.ct`. cute looks
for it in `lib/`, `examples/`, `test/` and `src/` of the current
[package](packages.md), and in `lib/` of each package it requires. It is
an error if two of these places contain the same module.

There are three ways to import a module:

- `import M` lets you use a definition `x` of `M` as `M.x`;
- `import M as N` lets you use it as `N.x`;
- `open import M` lets you use it as `x`.

A data type is a namespace that contains its constructors, such as `ℕ.zero`.
`namespace ℕ where` can add more definitions to it. Constructors can also be
written without the type, like other definitions of the module.

Where an element of a data type is expected, a name that is not defined in
scope is looked up in the namespace of that type. If `favourite` is defined in
`namespace Colour`, then `chosen : Colour` can be defined by
`chosen => favourite`. If two types have a constructor `red`, the expected type
decides which one is meant. There are examples in
[`test/Programs/NamesByType.ct`](test/Programs/NamesByType.ct).

`N.x` always means the `x` inside `N`. What `N` is follows the usual rule
for names, so the nearest meaning counts: an argument called `N` hides a
module called `N`. If `N` is a module, a namespace or a record type, `x`
is a name declared there. If `N` is an element of a record type, `x` is one
of its [fields](#records).

After an `open import` you can choose which names it brings in:

- `using (a; b)` brings in only `a` and `b`;
- `hiding (a)` brings in everything except `a`;
- `renaming (a to b)` brings in `a` under the name `b`;
- `public` also passes the names on to every file that imports this one.

Every definition has a full name that includes its
module, such as `Builtin.Path.ap`. Two open modules can therefore define the
same name, and it is an error only if you use that name. There are more
examples in [`test/Programs/Modules.ct`](test/Programs/Modules.ct).

`namespace N where` puts definitions in the namespace `N`. You can open it
in three ways:

- `open N` applies to the rest of the file;
- `open N in e` applies only to `e`;
- `<= open N` applies to the clauses below it.

## Clauses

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
| `unfolding a b`, `folding a` | allows or stops the unfolding of `opaque` definitions in the clauses below                                                            |
| `open N`                     | opens a namespace                                                                                                                     |
| `box`                        | builds the goal as the lid of a box                                                                                                   |
| any other term               | applies a lemma or an eliminator, with a clause for each remaining premise, as in `<= isProp-sigma` [below](#lemmas-and-eliminators) |

```cute
open ℕ

opaque twice (n : ℕ) : ℕ
twice => n + n

twice-suc : (n : ℕ) → twice (suc n) ≡ suc (n + suc n)
twice-suc n <= unfolding twice
  n => refl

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

### Matching on computed values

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

### Building pairs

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

### Lemmas and eliminators

Any other term after `<=` is a lemma that is used to prove the goal. cute
matches the conclusion of the lemma with the goal. Every premise that this
does not determine needs a clause below, named after the parameter. Such a
clause lists all the arguments again, followed by the arguments of the
premise it proves.

`isProp-sigma` has two premises: `h` says that the first part of the pair
is a proposition, and `k` says the same for the second part:

```cute
open import Builtin.HLevel

unit-is-prop : isProp Unit
unit-is-prop ⋆ ⋆ => refl

only-star : (n : ℕ) → isProp ((x : Unit) × x ≡ ⋆)
only-star n <= isProp-sigma
  only-star.h n => unit-is-prop
  .k n x => isProp->isSet unit-is-prop x ⋆
```

You can leave out the name of the function before the dot. A clause can
use patterns, or continue with another rule. A premise that can be inferred
from the goal or from another clause does not need a clause. If a clause is
missing, the message lists the name and type of everything that is left to
prove:

```
error[C0502]: this lemma still needs a clause for each of these:
  .k : (x : Unit) → isProp (x ≡ ⋆)
```

You can pass arguments to the lemma, as in any application. This is
necessary for a parameter without a name, because a clause could not refer
to it. If only one premise is left, its clauses can omit the name:
`n x => …`.

A lemma that proves `P n` for one of its own parameters `P` is an
eliminator, and you can use it like `elim`. cute infers `P` from the goal.
After the name of the eliminator, write the values to match on and its
other arguments, in order. Every parameter whose type mentions `P` is a
case and needs a clause:

```cute
two-steps {P : ℕ → Type ℓ} (at-zero : P 0) (at-one : P 1)
  (further : (n : ℕ) → P n → P (suc (suc n)))
  : (n : ℕ) → P n
two-steps n <= elim n
  zero => at-zero
  (suc zero) => at-one
  (suc (suc n)) => further n (two-steps at-zero at-one further n)

plus-zero : (n : ℕ) → n + 0 ≡ n
plus-zero n <= two-steps n
  zero => refl
  (suc zero) => refl
  (suc (suc m)) | h => ap (suc (suc ◌)) h
```

The pattern of each case is the argument that `P` has in the type of that
case. As with `elim`, a clause lists all the arguments again. After a `|`
come the remaining arguments of the case, in order. Here that is `h`, the
induction hypothesis for `m`. Each case needs exactly one clause, and the
pattern must match the case exactly: it cannot be more specific or more
general. You can use further rules below the clause.

You can also write the name of the case instead of its pattern, followed by
all of its arguments in order:

```cute
halved : ℕ → ℕ
halved n <= two-steps n
  .at-zero n => 0
  .at-one n => 0
  .further n m h => suc h
```

In a clause with a name, the argument `n` stands for the whole value of the
case, here `suc (suc m)`. You need the name when the pattern does not
identify the case. This happens when two cases have the same pattern, or
when the type of a case does not apply `P` to a pattern, as in
`(x : A) → isProp (P x)`. Clauses with patterns and clauses with names can
appear below the same rule.

As with `elim`, you can match on a computed value, and `in p` gives a proof
of the equation. The types of arguments that depend on the value change
with it. In a function that calls itself below such a rule, you cannot also
use `h`: the recursion makes cute prove a stronger statement, so `h` has a
different type.

### Local definitions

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

### Opaque definitions

An `opaque` definition affects only the elaborator. The kernel can always
unfold it.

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

## Records

A record type is a type with named fields. The type of a field can use the
fields before it:

```cute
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

Types and levels:

- `Monoid 0` is the type of monoids whose elements form a `Type 0`. The
  level is written because it cannot be inferred here. It can be inferred,
  and left out, after `include` and before `with [ .Element => ℕ ]`.
- Levels come after the name of the record, followed by the parameters:
  `record Over ℓ (A : Type ℓ) : Type ℓ where`. The fields can use only the
  levels that are listed there.
- `x y : A` declares two fields of the same type.
- A record can contain operator declarations such as
  `left ◌·◌ stronger than ◌≡◌`.

Using a record:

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

Building a record:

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

### Records within records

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

Two records are different types even if they have the same fields, and a
record type is different from the corresponding type of pairs. Every
element of a record type is equal to the one built from its fields.

Internally, a record is a nested pair. `<= unfolding Point` and `#normal`
show that pair. The kernel works only with these pairs, so it does not
distinguish two records with the same fields.

## Boxes

A box is a notation for `hcomp`. The walls are above the line and the floor
is below it, and the result is the missing lid:

```cute
joined {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c
joined i <= box
  i = 0 ↦ refl
  i = 1 ↦ q
  ────────────
  p i
```

Each wall is a path that starts at the floor. With `box j`, the variable
`j` runs along the walls, and you write each wall as a term that can use
`j`.

To stack boxes, add another line with more walls above it. The lid of the
lower box is then the floor of the upper one.

To use a box inside an expression, give it a name after `where`:

```cute
twofold {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : Path (A × A) (a , a) (c , c)
twofold i => lid i , lid i
  where
    lid : _ ≡ _
    lid i <= box
      i = 0 ↦ refl
      i = 1 ↦ q
      ────────────
      p i
```

Messages show the lid as `hcomp {A} (λ j → [ … ]) floor`.

## Comments

A comment starts with `--` and ends at the end of the line. The comments
directly above a definition become its description on the API pages. They
are written in Markdown, with these additions:

- `$…$` is an inline TeX formula. `$$…$$` on separate lines is a displayed
  formula.
- A name in backquotes links to its definition.
- A `tikzcd` code block is a commutative diagram. A `tikz` code block is
  any other drawing, such as a string diagram. Both can start with options
  in square brackets.

````cute
-- The square of $p$ and $q$ commutes, see `ap`:
--
-- ```tikzcd
-- a \arrow[r, "p"] \arrow[d, "q"'] & b \arrow[d, "r"] \\
-- c \arrow[r, "s"']                & d
-- ```
````

```tikzcd
a \arrow[r, "p"] \arrow[d, "q"'] & b \arrow[d, "r"] \\
c \arrow[r, "s"']                & d
```

You do not have to draw boxes yourself. On its page, every box with walls
in one or two directions has a checkbox that opens a drawing, with the
corners and edges already computed. Point at a line of the box to highlight
its wall and to name the edges, or point at the drawing to highlight the
line. For a cube, a slider moves a cut through it, and the slice is drawn
below. A double line is a constant edge, and a dashed line belongs to the
lid.
