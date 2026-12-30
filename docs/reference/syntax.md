---
title: Syntax
---

As in Agda, except for what this page says.

## Definitions

```cute
open import Cute.Path
open import Cute.Data.Nat

constant {A B : Type ℓ} (a : A) : B → A
constant b => a
```

Parameters left of the colon are in scope in the clauses, which do not
repeat them. A recursive call still gives them.

A level that a type names, such as `ℓ`, is an implicit parameter. It
needs no declaration, and where the arguments settle it you do not write
it. `Map P P` below finds both of its levels from `P`. `Pointed` has no
arguments to find its level from, so there it is written, as in
`Type ℓ`:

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

- Levels that are written stand right after the name, in the order in
  which the type first names them. Either all of them are written or
  none.
- What begins with `ℓ` is a level, and so are `(ℓ + 1)` and `(ℓ ⊔ ℓ')`.
- A numeral or a `_` is a level where the definition takes no argument,
  as in `Pointed 0`, and where one beside it is a level, as in
  `Map ℓ 0 P Q`. Else it is the argument.
- Messages show the levels of a name only where two types look the same
  without them.

In expressions:

- `(x : A) × B` is a Σ type, `(a , b , c)` a tuple, nested to the right,
  and `p.1` and `p.2` are its two parts. So `p.2.1` is the middle of
  three.
- `(e : A)` is an annotation and `?name` a hole. `_` means "infer this".
- A numeral is of the type wanted where it stands: `0` in ℕ or ℤ, `-1`
  in ℤ, and `# 3` in a type with a constructor `#◌`. `∧` and `∨` join
  points of `𝕀`, and truths where a truth is wanted.
- `"a\n"` is a `String` and `'a'` a `Rune`, with the escapes of heff:
  see [Strings](strings.md). A `'` begins a rune only where a word
  begins, so `x'` is a name.
- `[ a , b , c ]` is `a ∷ b ∷ c ∷ nil`, and `[ ]` is `nil`, in patterns
  too. It is of the type wanted where it stands, which may be any with
  constructors `nil` and `◌∷◌`. An element that is a pair has brackets
  of its own, and so has a `λ` with more after it.
- A clause, a `let` and a `λ` take tuples apart:
  `let (a , b , c) = e in`, `λ (x , y) → e`. In a `let` and a `λ` the
  names stand for the parts themselves.
- Faces are written `[ i = 0 ↦ a | j = 1 ↦ b ]`.

Other statements:

| Statement                    |                                                                                    |
| ---------------------------- | ---------------------------------------------------------------------------------- |
| `data T : Type ℓ where`      | a type and its constructors, paths among them                                      |
| `record R : Type ℓ where`    | a type of values with named [fields](#records)                                     |
| `include R as x`             | the fields of the record `R` as [fields of another](#records-within-records)       |
| `postulate x : A`            | takes `x` as given; `cute check` [says what rests on it](trust.md#postulates)      |
| `opaque f`                   | a definition that unfolds only where asked to                                      |
| `#normal e`                  | prints what `e` computes to, and stops at a definition that did not go through     |
| `#write e to "FILE"`         | writes the string `e` computes to, beside the file it stands in                    |
| `#extract fs as M to "FILE"` | writes the functions `fs` as the heff module `M`, beside the file it stands in     |
| `#refuse`                    | holds when the block under it does not check, and prints why                       |
| `accelerate f operation`     | ties a function of numbers to a built-in operation, once its equations are checked |

## Operators

`◌` marks the arguments of an operator, as in `◌+◌`. In an expression it
leaves an argument out: `(◌+ 1)`, `(p ◌)`. The function begins at the
nearest brackets. If no function is wanted there, it begins at the next
brackets out where one is: `ap (suc (suc ◌)) p` is
`ap (λ x → suc (suc x)) p`, because `suc` takes a number. It never
leaves a `λ` or a `let`, and brackets with a `◌` of their own take no
other in. `PathP (Vector A (e ◌)) v w` is
`PathP (λ i → Vector A (e i)) v w` in the same way, and so for `transp`.

```cute fragment
order addition
order multiplication stronger than addition

left ◌+◌ ◌-◌ in addition
left ◌*◌ in multiplication
right ◌∷◌ weaker than addition
```

The relation is not transitive. An expression that does not read in
exactly one way is an error. `≡`, `×` and `→` are weaker than every
other operator unless declared otherwise, and so is an operator that is
declared weaker than one of them. How such an operator stands to the
other two has to be said,
`right ¬◌ weaker than ◌≡◌, stronger than ◌×◌ ◌→◌`, where they meet. More
in [`test/Programs/Operators.ct`](test/Programs/Operators.ct).

## Modules

`open import Cute.Data.Nat` is `Cute/Data/Nat.ct`, looked for in `lib/`,
`examples/`, `test/` and `src/` of the [package](packages.md), and in
`lib/` of each package it requires. The same module in two places is an
error.

`import M`, `import M as N`, `open import M`, and with it
`using (a; b)`, `hiding (a)`, `renaming (a to b)` and `public` mean what
they do in Agda. Every name carries its module, `Cute.Path.ap`, so a
name two open modules share is an error only where it is used. More in
[`test/Programs/Modules.ct`](test/Programs/Modules.ct).

`namespace N where` puts definitions under `N`. `open N` reaches the end
of the file, `open N in e` only `e`, and `<= open N` the clauses below
it. The constructors of a `data` in `N` can be used under the same
conditions.

## Clauses

`f p => e` answers. `f p <= rule` changes the goal, and the clauses
indented below it go on from there. Each says all the arguments again,
as they are now; the name `f` may be left out:

| Rule                         |                                                                                                                                           |
| ---------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------- |
| `elim e …`                   | tells apart the cases of `e`, and of any others after it                                                                                  |
| `elim e in p`                | the same for one `e`, and in each case `p` proves that `e` equals the value it has there                                                  |
| `intro`                      | takes one more argument                                                                                                                   |
| `split`                      | builds a pair or a record, by a clause for each part or field                                                                             |
| `unfolding a b`, `folding a` | lets `opaque` definitions unfold below, or not                                                                                            |
| `open N`                     | opens a namespace                                                                                                                         |
| `box`                        | builds the goal as a lid                                                                                                                  |
| any other term               | applies it, a lemma or an eliminator, and leaves what it still needs as clauses, as in `<= isProp-sigma` [below](#lemmas-and-eliminators) |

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

Only a rule tells cases apart. A clause without one still names the
parts of what has one shape: a pair, `⋆`, or a type with a single
constructor. What has several constructors, or none, needs `elim`, also
inside a pair:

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
only a rule tells cases apart: write
  before n <= elim n
with the clauses below it
```

Where the type has no constructors, `absurd e <= elim e` is all, with no
clauses below it.

An argument is taken apart where it stands. What is no argument, a value
computed or a parameter left of the colon, comes after them and a `|`.
What `e` came to takes its place in the goal and in the types of the
arguments:

```cute
open import Cute.Data.Bool
open import Cute.Data.Empty
open import Cute.Data.Unit

isTrue-to-path : (f : ℕ → Bool) (n : ℕ) → isTrue (f n) → f n ≡ true
isTrue-to-path f n p <= elim (f n)
  f n p | true => refl
  f n p | false => absurd p
```

Under `false`, the goal is `false ≡ true` and `p` is an element of
`isTrue false`, which is empty. Where an argument would then make no
sense, they all stay as they are. An argument that `intro` takes later
stands before the `|` too: `x | zero => …`.

Several are taken apart in turn, with one row of clauses for all of
them, the same as one `elim` within the clauses of another:

```cute
distance : ℕ → ℕ → ℕ
distance m n <= elim m n
  zero zero => 0
  zero (suc l) => suc l
  (suc k) zero => suc k
  (suc k) (suc l) => distance k l
```

A later one is split where a clause tells its cases apart. Each that is
no argument has a `|` of its own in the clauses, in the order of the
rule.

`elim` takes what it tells apart as a function takes its arguments, so a
computed value stands in brackets: `elim (f n)`, `elim (m ℕ.≤? n)`,
`elim (f n) m`. `elim f n` would take `f` apart, and is refused.

`elim (f n)` replaces `f n` by `true` or `false` in the goal and in the
arguments, but afterwards nothing says that `f n` had that value. Where
a proof needs to know, `in p` keeps it: `p` is a proof of `f n ≡ true`
in the first case and of `f n ≡ false` in the second. Below, `use` asks
for just such a proof. `in` stands after a single `e`:

```cute
when-true (f : ℕ → Bool) (use : (n : ℕ) → f n ≡ true → ℕ) (n : ℕ) : ℕ
when-true <= elim (f n) in p
  | true => use n p
  | false => 0
```

An expression never takes a value apart itself: a definition after
[`where`](#clauses) does, or a rule.

`=` is only for the names of `let` and the faces of a box.

A pair is built by a clause for `.1` and one for `.2`, under `split` or
right away, and more arguments may follow:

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

What `.1` is stands in the type of `.2`.

### Lemmas and eliminators

Any other term after `<=` is a lemma to prove the goal by. Its
conclusion is matched with the goal, and each of its premises that this
does not settle becomes a clause below, named after the parameter. Such
a clause says all the arguments again, and then those of what it proves.

`isProp-sigma` has two premises: `h`, that the first part of the pair is
a proposition, and `k`, that the second is:

```cute
open import Cute.HLevel

unit-is-prop : isProp Unit
unit-is-prop ⋆ ⋆ => refl

only-star : (n : ℕ) → isProp ((x : Unit) × x ≡ ⋆)
only-star n <= isProp-sigma
  only-star.h n => unit-is-prop
  .k n x => isProp->isSet unit-is-prop x ⋆
```

The name of the function may be left out before the dot. A clause may
take arguments apart, or go on by another rule. What the goal, or a
clause, settles needs no clause of its own. If one is missing, the
message has the name and the type of all that is still to be shown:

```
the lemma leaves to show, each by a clause of its own:
  .k : (x : Unit) → isProp (x ≡ ⋆)
```

The lemma may be given arguments, as in any application. A parameter
that has no name must be, since no clause could be named after it.

Where only one thing is left, its clauses may go without the name:
`n x => …`.

Where a lemma shows `P n` for a parameter `P` of its own, it is an
eliminator like `elim`, and `P` is found from the goal. After its name
stand what it takes apart and its other arguments, in order. What speaks
of `P` is a case, and has a clause:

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

The pattern of a case is what `P` is applied to in it. The arguments are
all said again, as below `elim`, and after a `|` comes what else the
case is given, in order: here `h`, that it holds for `m`. Each case has
one clause, and its pattern is neither finer nor coarser than the case.
Rules may follow below it.

The name of a case serves as well, with all it is given in order:

```cute
halved : ℕ → ℕ
halved n <= two-steps n
  .at-zero n => 0
  .at-one n => 0
  .further n m h => suc h
```

Where the patterns of two cases are the same, or a case shows no `P` of
a pattern, as `(x : A) → isProp (P x)`, only the name tells which is
meant. One rule may have clauses of both kinds. In a clause by name, the
argument `n` is what the case is about, here `suc (suc m)`.

What is taken apart may be a value computed, and `in p` names the
equation, as for `elim`. The arguments whose types depend on it go
along. A function that calls itself below such a rule does not use `h`
too: the results are then of a type that says more.

What an answer uses may be defined after it, by `where`. Such a
definition has a type and clauses as one at the top has, with arguments
and rules, and may call itself. It sees the arguments of the clause it
hangs under and the definitions above it:

```cute
open import Cute.Data.List

reverse {A : Type ℓ} (xs : List A) : List A
reverse => onto xs nil
  where
    onto : List A → List A → List A
    onto xs done <= elim xs
      nil done => done
      (x ∷ rest) done => onto rest (x ∷ done)
```

It begins on the line below `where`. Under a rule, `where` stands at the
column of the clauses, after the last of them, and is for all of them.
It sees the arguments as they are in the clause with the rule, not what
the rule takes apart or unfolds:

```cute
scaled (n by : ℕ) : ℕ
scaled <= elim n
  | zero => 0
  | suc k => step (scaled k by)
  where
    step : ℕ → ℕ
    step m => m + by
```

The definition itself can be called there only on what is smaller, as
elsewhere.

Unfolding is the elaborator's business alone: the kernel sees every
definition.

## Recursion

Clauses compile to eliminators, so every definition ends. A recursive
call takes a part of an argument, any number of constructors down.

- For calls more than one down, the arguments before the recursive one
  must stay the same. Higher inductive types, types with indices and
  arguments under a function are not supported there.
- Mutual and nested types are written as one family over an index, as in
  [`Cute.Data.Rose`](../api/Cute/Data/Rose.md).

## Records

A record type names its fields. A later field may use those before it:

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

- `Monoid 0` is the type of the monoids whose elements form a `Type 0`.
  The level is written there because nothing else settles it. After
  `include` and before `with [ .Element => ℕ ]` it is found, and left
  out.
- The levels stand after the name, and then the parameters:
  `record Over ℓ (A : Type ℓ) : Type ℓ where`. A field may use no other
  level.
- `(open M : Monoid ℓ)` takes an argument `M` and lets all that follows
  name its fields as the record does, operators among them: the rest of
  the type, and every clause.
- `open Monoid M in e` does so in `e` alone, for a monoid that is no
  argument, as in `open Monoid sums in 2 · 3`. The record is named
  because it says how the operators are read.
- `M .unit` takes a field of what stands right before it, as `p.1` does:
  `f M .unit` is `f (M .unit)`. `Monoid.unit` is the function that does
  so.
- `x y : A` names two fields. `left ◌·◌ stronger than ◌≡◌` may stand
  among them, and holds in the record.
- `<= split` wants a clause for each field, in any order. The arguments
  come first: `f x .unit => e`.
- A path between two records is a path for each field.

```cute
record Point : Type 0 where
  x y : ℕ

same-point (p q : Point) (a : p .x ≡ q .x) (b : p .y ≡ q .y) : p ≡ q
same-point i <= split
  i .x => a i
  i .y => b i
```

### Records within records

`include` takes the fields of another record in:

```cute
open import Cute.Data.Int
open import Cute.Data.Integer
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

- They are fields like the others, so `<= split` asks for all of them
  side by side, and `G .unit` takes one.
- `as monoid` names the whole that was taken in: `G .monoid` is the
  monoid that the fields make. `<= split` does not ask for it. A group
  is no monoid unless it is named so.
- An operator taken in is as strong as it was. With
  `renaming [ .◌·◌ => ◌+◌ , .unit => zero ]` before `as` the fields have
  other names, and an operator with another name is placed anew.
- A name that comes in twice is an error. Rename one, or fix it.

`Monoid with [ .Element => A ]` is the type of the monoids on `A`:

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

- `x M.· y` is `M .◌·◌ x y`, as strong as the operator is in the record.
  The type of `M` has to begin with the name of the record where `M` is
  taken.
- `M .Element` is `A` by computing, and `<= split` asks for the other
  fields.
- Such an `M` may stand where a `Monoid ℓ` is wanted, and a monoid whose
  `.Element` computes to `A` where such an `M` is.
- Where the type of a field speaks of another, that one is fixed too:
  `.unit` only with `.Element`. Commas part the fields, and a function
  or a pair needs brackets:
  `[ .Element => A , .unit-left => (λ x → p x) ]`.
- `with` stands after the name of a record and its arguments. What it
  fixes is said there in terms of what is around, not of the other
  fields.

Two records are two types, even with the same fields, and none is a type
of pairs. A record is equal to the one built from its fields.
`<= unfolding Point` shows the pairs it is made of: the kernel knows
nothing but those, and there two records with the same fields are one
type. `#normal` shows them too.

## Boxes

`hcomp` puts the lid on a box: walls above the line, the floor below it.

```cute
joined {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c
joined i <= box
  i = 0 ↦ refl
  i = 1 ↦ q
  ────────────
  p i
```

A wall is a path up from the floor; `box j` names the way up instead.
Another line stacks another box, whose floor is the lid below. The lid
of a box within an expression is a definition of its own, after `where`:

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

In messages the lid is `hcomp {A} (λ j → [ … ]) floor`.

## Remarks

`--` begins a remark, to the end of its line. The remarks right above a
definition are its description on the API pages, and are Markdown:

- `$…$` is mathematics in TeX, and `$$…$$` on lines of their own is a
  formula by itself.
- A name in backquotes links to its definition.
- A block of `tikzcd` is a commutative diagram, and one of `tikz` any
  other drawing, such as a string diagram. Either may begin with options
  in brackets.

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

Boxes need no drawing by hand: each one with walls in one or two
directions has a checkbox beside it on its page, which opens a drawing
with the corners and edges computed. Point at a line of the box to light
its wall and name the edges, or at the drawing to light the line. A cube
has a slider that cuts it across, with the slice drawn below. A double
line is an edge that stands still, and a dashed one is of the lid.
