---
title: Errors
---

Every error has a code. This page explains each code and how to fix the
error. `cute check` prints an error like this:

```
FILE:ROW:COLUMN: error[C0301]: MESSAGE
  help: ADVICE
```

The `help` line only appears if there is specific advice. If a statement
below `#refuse` fails, as it should, cute prints `refused[C0301]` instead
of `error[C0301]`. Holes do not have a code.

Each example is a complete file, and its first error has the code of its
section.

## Reading

### C0001

**Invalid character**

The file contains bytes that are not valid UTF-8. Save the file as
UTF-8. There is no example here, because this page must be valid UTF-8
itself.

### C0002

**Unfinished string or rune**

A string or a rune must be closed on the line where it starts. In the C and
heff files of [contracts](contracts.md), this is also the error for a comment
that is not closed.

```cute fragment
open import Builtin.String

greeting : String
greeting => "hello
```

### C0003

**Invalid rune or escape**

A rune is a single character or a single escape between two `'`. In
`\u{…}`, the number must be a Unicode scalar value. cute does not have
string interpolation, so `\(` is not allowed in a string.

```cute fragment
open import Builtin.Rune

letter : Rune
letter => 'ab'
```

### C0004

**Unexpected word**

This word cannot appear here. If only a few things could, the message
lists them.

```cute fragment
open import Builtin.Nat

first : ℕ → ℕ → ℕ
first m n <= elim m | n
  m n => m
```

### C0005

**Something else was expected**

The message says what was expected here and what was found.

```cute fragment
open import Builtin.Nat

namespace Numbers
  three : ℕ
  three => 3
```

### C0006

**Unexpected end**

The text ends, or the next definition begins, before this one is
complete.

```cute fragment
open import Builtin.Nat

number : ℕ
number => (3
```

### C0007

**Unmatched closing bracket**

Remove the bracket, or add the opening one.

```cute fragment
open import Builtin.Nat

number : ℕ
number => 3)
```

### C0008

**Wrong indentation**

All lines of a block must start in the same column. Indent a line
further only to continue the line above, or to start a block after a
word such as `where`.

```cute fragment
open import Builtin.Nat

number : ℕ
number => 3
   other : ℕ
```

### C0009

**Misplaced `where`**

`where` must be the last word on its line, and its definitions go on the
lines below, indented further. Below a rule such as `elim`, the `where`
comes after all the clauses.

```cute fragment
open import Builtin.Nat

number : ℕ
number => three
  where three : ℕ
        three => 3
```

## Syntax

### C0101

**Incomplete expression or statement**

Something is missing from the expression or statement. The message shows
what its full form looks like.

```cute fragment
open import Builtin.Path

same {A : Type 0} (a : A) : Type 0
same => PathP a a
```

### C0102

**Invalid name**

Keywords such as `Type` cannot be used as names. Each part of a module
name must begin with a capital letter.

```cute fragment
open import Builtin.Nat

record Type : Type 0 where
  size : ℕ
```

### C0103

**Operators that cannot be combined**

No precedence is declared between these operators. Add brackets, or
[declare one](operators.md#precedence).

```cute fragment
order sums
postulate A : Type 0
postulate a : A
postulate ◌+◌ : A → A → A
postulate ◌&◌ : A → A → A
left ◌+◌ in sums
left ◌&◌

b : A
b => a + a & a
```

### C0104

**Ambiguous expression**

This expression can be read in more than one way. Add brackets.

```cute fragment
open import Builtin.Nat

open import Builtin.List

functions : List (ℕ → ℕ)
functions => [ λ n → n , suc ]
```

### C0105

**A part or field without a term**

`.1`, `.2` and fields must come after a term, as in `p.1` and `M.unit`.
To use a field as a function, write `(◌.unit)`.

A pattern cannot be a field either. In a clause that defines a field, put a
space before it: `f x .unit => e`.

```cute fragment
open import Builtin.Nat

record Point : Type 0 where
  x y : ℕ

across : Point → ℕ
across => .x
```

### C0106

**Not allowed here**

This is valid syntax, but it is only allowed in another place. The
message says where.

```cute fragment
namespace Numbers where
  open import Builtin.Nat
```

### C0107

**Invalid import list**

Only `open import` can have `using`, `hiding` or `renaming`, and an
import can have either `using` or `hiding`, but not both.

```cute fragment
import Builtin.Nat using (ℕ)
```

### C0108

**Missing definition, or a postulate with parameters**

A definition needs at least one clause below its type. If you do not
have one yet, write a hole: `f => ?`. A postulate cannot have parameters
before the colon, so write them in its type.

```cute fragment
open import Builtin.Nat

number : ℕ
```

### C0109

**A clause of another function**

The clauses of a function must come directly below its type and start
with its name.

```cute fragment
open import Builtin.Nat

open ℕ

double : ℕ → ℕ
twice n => n + n
```

### C0110

**A clause without an answer**

A clause needs `=>` and a term, or `<=` and a rule. You can only leave
them out if the clause contains the impossible pattern `()`.

```cute fragment
open import Builtin.Nat

double : ℕ → ℕ
double n
```

### C0111

**A numeral used as a pattern**

Patterns are built from constructors. Write `zero` or `(suc zero)`
instead of `0` or `1`.

```cute fragment
open import Builtin.Nat

before : ℕ → ℕ
before n <= elim n
  0 => 0
  (suc n) => n
```

### C0112

**Missing brackets after `elim`**

`elim f n` takes apart two values, `f` and `n`. To take apart the result
of `f n`, write `elim (f n)`.

```cute fragment
open import Builtin.Nat
open import Builtin.Bool

pick (f : ℕ → Bool) (n : ℕ) : ℕ
pick <= elim f n
  | true => 0
  | false => n
```

### C0113

**Invalid constructor type**

The type of a constructor must end in the type being defined. If the
constructor takes points of `𝕀`, they must come after its other
arguments.

```cute fragment
open import Builtin.Nat

data Tree : Type 0 where
  leaf : ℕ
```

### C0114

**Different variables in `comp`**

The type and the sides of `comp` depend on the same variable, so they
must use the same name for it.

```cute fragment
along (A : Type 0) (a : A) : A
along => comp (λ i → A) (λ j → [ ]) a
```

## Operators

### C0151

**Unknown operator or order**

A precedence can only refer to operators and orders of this file and of the
modules it imports. Declare the order first, or import the module that
contains it.

```cute fragment
postulate A : Type 0
postulate ◌+◌ : A → A → A
left ◌+◌ in sums
```

### C0152

**Precedence declared twice**

In one namespace, an order and the precedence of an operator can only be
declared once.

```cute fragment
order sums
order sums
```

### C0153

**Circular precedence**

These declarations would make an operator stronger than itself. Remove
one of them.

```cute fragment
postulate A : Type 0
postulate ◌+◌ : A → A → A
postulate ◌*◌ : A → A → A
left ◌+◌
left ◌*◌ stronger than ◌+◌, weaker than ◌+◌
```

### C0154

**Operator from another file**

The precedence of an operator can only be declared in the file that
defines the operator.

```cute fragment
left ◌+◌
```

### C0155

**Unknown built-in operation**

`accelerate` supports `addition`, `subtraction`, `multiplication`,
`order`, `sameness`, `quotient` and `remainder`.

```cute fragment
open import Builtin.Nat

open ℕ

double : ℕ → ℕ
double n => n + n

accelerate double doubling
```

## Names

### C0201

**Name not in scope**

Check the spelling. The name may also be defined further down, or in a
module that is not imported.

```cute fragment
open import Builtin.Nat

number : ℕ
number => suc nmber
```

### C0202

**Unknown namespace**

`open` needs the name of a namespace that is in scope. Check the
spelling and the imports.

```cute fragment
open Numbers
```

### C0203

**Name not found in a module**

The module does not define this name. Check the spelling, or look at the
page of the module.

```cute fragment
open import Builtin.Nat using (double)
```

### C0204

**Missing import for a literal**

String literals need `Builtin.String`, and rune literals need
`Builtin.Rune`.

```cute fragment
#normal "hello"
```

### C0205

**Ambiguous name**

Two open modules or namespaces define this name. Write the full name, or
hide it in one of the imports.

```cute fragment
open import Cute.HITs.Flattening
open import Cute.Truncated

#normal carried
```

### C0206

**Name defined twice**

Rename one of the definitions, or put them in different namespaces.

```cute fragment
open import Builtin.Nat

number : ℕ
number => 3

number : ℕ
number => 4
```

### C0207

**Name already in use**

An open module or namespace already has this name. Hide it in the
import, or choose another name.

```cute fragment
open import Builtin.Nat

ℕ : Type 1
ℕ => Type 0
```

### C0208

**Module not found**

No file has this module name in the directories that the message lists.
Check the spelling. If the module belongs to another package, add that
package with `cute get`. Outside a [package](packages.md), only modules whose
names begin with `Builtin` can be imported.

```cute fragment
open import Builtin.Natural
```

### C0209

**Module found in more than one place**

Two packages, or two directories of one package, have a file for this
module. Rename one of the files.

### C0210

**Module that imports itself**

The imports lead from this file back to itself. Move what both files need
into a third one.

### C0211

**Two files for one module**

Two of the files you are checking have the same module name, such as
`lib/Numbers.ct` and `src/Numbers.ct`. Rename one of them.

## Types

### C0301

**Not equal**

Usually, the type of a term is not the expected type. The message shows
both. If the term is `refl`, its two sides do not compute to the same
value. They may still be equal, but you need another proof.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

open ℕ

wrong : 1 + 1 ≡ 3
wrong => refl
```

### C0302

**Equality cannot be decided**

There is not enough information to tell whether two terms are equal.
Give an implicit argument, as in `f {n}`, or the type of a term, as in
`(e : A)`.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

at-zero {f : ℕ → ℕ} (p : f 0 ≡ 0) : ℕ
at-zero => 0

number : ℕ
number => at-zero refl
```

### C0303

**Argument cannot be read back**

An implicit argument should be [read back](reading-back.md) from the
result of a function, but no clause of the function gives this result,
or more than one does.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

data Sign : Type 0 where
  minus plus : Sign

value : Sign → ℕ
value s <= elim s
  minus => 0
  plus => 1

read {s : Sign} (p : value s ≡ 2) : Sign
read => s

wrong : Sign
wrong => read refl
```

### C0304

**Wrong kind of term**

The expected type does not allow this kind of term. For example, a `λ`
was used where a number is expected.

```cute fragment
open import Builtin.Nat

number : ℕ
number => λ n → n
```

### C0305

**Point of `𝕀` and element confused**

A point of `𝕀` is not an element of a type. A path must be applied to a
point of `𝕀`, and an ordinary function to an element.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

wrong (n : ℕ) (p : n ≡ n) : ℕ
wrong => p n
```

### C0306

**Type cannot be inferred**

The type of a list, a numeral or a `λ` often depends on where it is
used. Give the type, as in `([ 1 , 2 ] : List ℕ)`.

```cute fragment
#normal [ ]
```

### C0307

**Value cannot be inferred**

A `_` or an implicit argument could have more than one value. Write the
value.

```cute fragment
open import Builtin.Nat

number : ℕ
number => _
```

### C0308

**Inferred value out of scope**

The value of an implicit argument would depend on a variable that is not
in scope where the argument is given. In the example, `k` would have to
be `n`, but it must be the same for every `n`.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

constant {k : ℕ} (p : (n : ℕ) → n ≡ k) : ℕ
constant => k

number : ℕ
number => constant (λ n → refl)
```

### C0309

**`◌` belongs to an inner function**

In `PathP (F (g ◌)) a b`, if `F` takes a function, then `g ◌` is that
function, and `PathP` does not get a line. Write the line as `λ i → …`.

```cute fragment
open import Builtin.Nat

Shifted (f : ℕ → ℕ) : Type 0
Shifted => ℕ

wrong : Type 0
wrong => PathP (Shifted (suc ◌)) 0 0
```

### C0310

**Not a function**

A term is applied to an argument, but it is not a function. There may be
an extra argument or missing brackets.

```cute fragment
open import Builtin.Nat

wrong (n : ℕ) : ℕ
wrong => n 3
```

### C0311

**Not a pair**

`.1` and `.2` only work on pairs.

```cute fragment
open import Builtin.Nat

wrong (n : ℕ) : ℕ
wrong => n.1
```

### C0312

**Rule cannot be used on a hole**

You asked `cute serve` to refine a hole with a rule that does not work
for its goal. This error does not occur when you check a file.

### C0313

**Implicit and explicit arguments confused**

Write `{x}` only for an implicit argument. A `λ` must also have the same
kind of argument as its type.

```cute fragment
open import Builtin.Nat

wrong : ℕ
wrong => suc {3}
```

### C0314

**Literal not supported by the type**

Numerals only work for types of numbers. A list literal needs a type
with the constructors `nil` and `◌∷◌`.

```cute fragment
open import Builtin.Nat
open import Builtin.Bool

wrong : Bool
wrong => [ ]
```

### C0315

**Line that is not constant**

In `transp (λ i → A) φ a`, the line `A` must be constant where `φ` is `1`,
because the result there is `a` itself. Write `0` for `φ` if the line is not
constant anywhere.

```cute fragment
open import Builtin.Path

moved {A B : Type 0} (p : A ≡ B) (a : A) : B
moved => transp (λ i → p i) 1 a
```

### C0316

**Sides that do not agree**

Two sides of a [box](boxes.md) or of a `Glue` type must have the same value
where both of their faces hold. In this example, both walls apply where
`i = 0`, but `p` and `q` can be different paths.

```cute fragment
open import Builtin.Path

lid {A : Type 0} {a : A} (p q : a ≡ a) : a ≡ a
lid i <= box j
  i = 0 ↦ p j
  i = 0 ↦ q j
  i = 1 ↦ a
  ───────────
  a
```

### C0317

**Missing side of `glue`**

An element of a `Glue` type needs one side for each face of the type. Here,
the side for `i = 1` is missing.

```cute fragment
open import Builtin.Path
open import Builtin.Equiv

along {A B : Type 0} (e : A ≃ B) (a : A) : PathP (λ i → ua e i) a (e.map a)
along => λ i → glue [ i = 0 ↦ a ] (e.map a)
```

## Levels

### C0351

**Level cannot be inferred**

Write the level, as in `Monoid 0`.

```cute fragment
open import Builtin.Path

Pointed : Type (ℓ + 1)
Pointed => (A : Type ℓ) × A

forget : Pointed → Type 0
forget P => (A : Type 0) → A
```

### C0352

**Level missing from the type**

A definition can only use levels that appear in its type.

```cute fragment
open import Builtin.Nat

number : ℕ
number => let A : Type 1 = Type ℓ in 0
```

### C0353

**Misplaced level**

A level is not a term. You can only write one directly after `Type`, or
after a name that takes levels.

```cute fragment
open import Builtin.Nat

wrong : ℕ
wrong => suc (ℓ + 1)
```

### C0354

**Wrong number of levels**

Write all the levels of a name, or none of them.

```cute fragment
open import Builtin.Nat

wrong : ℕ ℓ
wrong => 0
```

## Clauses

### C0401

**Missing clause**

Add a clause for the case in the message.

```cute fragment
open import Builtin.Nat

before : ℕ → ℕ
before n <= elim n
  zero => 0
```

### C0402

**Unreachable clause**

The clauses above this one already cover all its cases.

```cute fragment
open import Builtin.Nat

first : ℕ → ℕ
first n => n
first m => 0
```

### C0403

**Pattern without a rule**

A constructor pattern is only allowed below a rule such as `elim`. The
help shows the rule to add.

```cute fragment
open import Builtin.Nat

before : ℕ → ℕ
before zero => 0
before (suc n) => n
```

### C0404

**Name bound twice**

Use a different name for each argument of a clause.

```cute fragment
open import Builtin.Nat

first : ℕ → ℕ → ℕ
first n n => n
```

### C0405

**Wrong number of patterns**

A clause needs one pattern for each argument, and a constructor pattern
needs all the arguments of the constructor.

```cute fragment
open import Builtin.Nat

open ℕ

double : ℕ → ℕ
double m n => m + n
```

### C0406

**Pattern of another type**

This pattern does not belong to the type being matched. Use one of the
constructors of that type, or `(a , b)` for a pair.

```cute fragment
open import Builtin.Nat
open import Builtin.Bool

before : ℕ → ℕ
before n <= elim n
  true => 0
  false => 1
```

### C0407

**A part used as a pattern**

`.1`, `.2` and fields select what a clause defines. They cannot match an
argument. Use `(a , b)` to match a pair. There is no example here,
because cute reports [C0105](#c0105) or [C0415](#c0415) first in a `.ct`
file.

### C0408

**Unexpected `|` in a clause**

`|` is only used below `elim e` if `e` is not an argument. If `e` is an
argument, write the pattern in its place.

```cute fragment
open import Builtin.Nat

before : ℕ → ℕ
before n <= elim n
  | zero => 0
  | (suc n) => n
```

### C0409

**`()` used for a possible value**

`()` means that no value is possible, so it only works for a type
without constructors. Write one clause for each constructor instead.

```cute fragment
open import Builtin.Nat

wrong : ℕ → ℕ
wrong n <= elim n
  ()
```

### C0410

**Clause outside its rule**

A clause below a rule must match the case that the rule is in. Clauses
for other cases go below the outer rule.

```cute fragment
open import Builtin.Nat

before : ℕ → ℕ
before n <= elim n
  (suc n) <= elim n
    (suc n) => n
    zero => 0
```

### C0411

**Type cannot be matched**

`elim` only works on elements of a type defined by `data`.

```cute fragment
open import Builtin.Nat

wrong : (ℕ → ℕ) → ℕ
wrong f <= elim f
  zero => 0
```

### C0412

**Same variable twice in `elim`**

Write each variable only once after `elim`.

```cute fragment
open import Builtin.Nat

wrong : ℕ → ℕ → ℕ
wrong m n <= elim m m
  m n => 0
```

### C0413

**`in` cannot be used here**

`elim e in p` gives the name `p` to the equation between `e` and its
pattern, so it only works for a single value. For several values, use
one `elim` below another.

```cute fragment
open import Builtin.Nat

wrong : ℕ → ℕ → ℕ
wrong m n <= elim m n in p
  m n => 0
```

### C0414

**Missing arguments below `elim`**

If `e` is not an argument, each clause below `elim e` needs all the
arguments first, then `|` and a pattern for `e`.

```cute fragment
open import Builtin.Nat
open import Builtin.Bool

pick : (f : ℕ → Bool) (n : ℕ) → ℕ
pick f n <= elim (f n)
  true => 0
  false => n
```

### C0415

**Wrong clause for a pair or record**

Below `split`, each clause must start with `.1`, `.2` or a field.
Clauses for parts and clauses for the whole value cannot be mixed, and
parts only work if the result is a pair or a record.

```cute fragment
open import Builtin.Nat

both : ℕ × ℕ
both <= split
  n => n
```

### C0416

**Recursion may not end**

A function can only call itself on a smaller argument, which means a
variable from a constructor pattern of the original argument.

```cute fragment
open import Builtin.Nat

forever : ℕ → ℕ
forever n => forever (suc n)
```

### C0417

**Data type is not allowed**

A `data` type cannot appear to the left of an arrow in the arguments of its
own constructors, and its universe must be large enough to hold them. The
message says which rule is broken.

```cute fragment
data Wrong : Type 0 where
  wrong : (Wrong → Wrong) → Wrong
```

### C0418

**Clause that does not agree with its ends**

The clause for a path constructor must agree with the clauses for its ends.
Replace each point in the clause by `0` and by `1`, and compare the result
with what the function gives for that end. Here, `loop` starts and ends at
`base`, so the last clause must be `0` at both ends.

```cute fragment
open import Cute.HITs.Circle
open import Builtin.Nat

count : S1 → ℕ
count x <= elim x
  base => 0
  (loop i) => 1
```

## Lemmas

### C0501

**Lemma does not prove the goal**

The conclusion of the lemma is not the current goal. Check the arguments
of the lemma, or use another one.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

open ℕ

unchanged (n : ℕ) : n + 0 ≡ n
unchanged => add-zero n

wrong : (n : ℕ) → n ≡ 0
wrong n <= unchanged n
```

### C0502

**Missing clauses for a lemma**

The lemma has assumptions that are not proved yet. Add a clause for each
one in the message.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

open ℕ

joined {A : Type 0} (a b c : A) (first : a ≡ b) (second : b ≡ c) : a ≡ c
joined => first ∙ second

wrong : (n : ℕ) → n + 0 ≡ n
wrong n <= joined (n + 0) n
  .first n => add-zero n
```

### C0503

**Unknown clause for a lemma**

The lemma does not need a clause with this name. Check the spelling. You
may also have given this argument directly already.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

joined {A : Type 0} (a b c : A) (first : a ≡ b) (second : b ≡ c) : a ≡ c
joined => first ∙ second

same : (n : ℕ) → n ≡ n
same n <= joined n n
  .first n => refl
  .second n => refl
  .third n => refl
```

### C0504

**Case given twice**

The case has one clause with its pattern and one with its name. Remove
one of them.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

two-steps {P : ℕ → Type ℓ} (at-zero : P 0) (at-one : P 1)
  (further : (n : ℕ) → P n → P (suc (suc n))) : (n : ℕ) → P n
two-steps n <= elim n
  zero => at-zero
  (suc zero) => at-one
  (suc (suc n)) => further n (two-steps at-zero at-one further n)

same : (n : ℕ) → n ≡ n
same n <= two-steps n
  zero => refl
  .at-zero n => refl
```

### C0505

**Missing `|` in a case**

In a case of an eliminator, extra arguments such as induction hypotheses
come after `|`. The message shows how the clause should start.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

two-steps {P : ℕ → Type ℓ} (at-zero : P 0) (at-one : P 1)
  (further : (n : ℕ) → P n → P (suc (suc n))) : (n : ℕ) → P n
two-steps n <= elim n
  zero => at-zero
  (suc zero) => at-one
  (suc (suc n)) => further n (two-steps at-zero at-one further n)

same : (n : ℕ) → n ≡ n
same n <= two-steps n
  (suc (suc m)) h => refl
```

### C0506

**No matching case**

The eliminator does not have a case with these patterns. The message
lists the cases it has.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

two-steps {P : ℕ → Type ℓ} (at-zero : P 0) (at-one : P 1)
  (further : (n : ℕ) → P n → P (suc (suc n))) : (n : ℕ) → P n
two-steps n <= elim n
  zero => at-zero
  (suc zero) => at-one
  (suc (suc n)) => further n (two-steps at-zero at-one further n)

same : (n : ℕ) → n ≡ n
same n <= two-steps n
  zero => refl
  (suc n) => refl
```

### C0507

**Clauses need names**

Patterns are not enough to tell which assumption of the lemma each
clause proves. Start each clause with one of the names in the message.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

open ℕ

same : (m n : ℕ) → m + n ≡ m + n
same m n <= ap
  m n => refl
```

### C0508

**Too many arguments for a lemma**

The remaining arguments are proved by clauses below the lemma, so do not
write them after its name.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

two-steps {P : ℕ → Type ℓ} (at-zero : P 0) (at-one : P 1)
  (further : (n : ℕ) → P n → P (suc (suc n))) : (n : ℕ) → P n
two-steps n <= elim n
  zero => at-zero
  (suc zero) => at-one
  (suc (suc n)) => further n (two-steps at-zero at-one further n)

same : (n : ℕ) → n ≡ n
same n <= two-steps n n
  .at-zero n => refl
```

### C0509

**Missing argument for an eliminator**

Write the value to take apart after the name of the eliminator.

```cute fragment
open import Builtin.Path
open import Builtin.Nat

two-steps {P : ℕ → Type ℓ} (at-zero : P 0) (at-one : P 1)
  (further : (n : ℕ) → P n → P (suc (suc n))) : (n : ℕ) → P n
two-steps n <= elim n
  zero => at-zero
  (suc zero) => at-one
  (suc (suc n)) => further n (two-steps at-zero at-one further n)

same : (n : ℕ) → n ≡ n
same n <= two-steps
  .at-zero n => refl
```

## Records

### C0601

**Unknown field**

The record does not have a field with this name. Check the spelling.

```cute fragment
open import Builtin.Nat

record Point : Type 0 where
  x y : ℕ

wrong (p : Point) : ℕ
wrong => p.z
```

### C0602

**Unnecessary clause for a field**

The value of this field is already known, from `with` in the type or
from the other fields. Remove the clause.

```cute fragment
open import Builtin.Nat

record Pointed ℓ : Type (ℓ + 1) where
  Element : Type ℓ
  point : Element

wrong : Pointed with [ .Element => ℕ ]
wrong <= split
  .Element => ℕ
  .point => 0
```

### C0603

**Invalid `with`**

`with` can fix each field only once and must leave at least one field
open. If the type of a fixed field depends on another field, you must
fix that one too.

```cute fragment
open import Builtin.Nat

record Pointed ℓ : Type (ℓ + 1) where
  Element : Type ℓ
  point : Element

wrong (P : Pointed 0 with [ .Element => ℕ , .Element => ℕ ]) : ℕ
wrong => 0
```

### C0604

**Duplicate field**

A record cannot have two fields with the same name, including the fields
that come from `include`.

```cute fragment
record Pointed ℓ : Type (ℓ + 1) where
  Element : Type ℓ
  point : Element

record Twice ℓ : Type (ℓ + 1) where
  include Pointed ℓ
  include Pointed ℓ
```

### C0605

**Not a record**

Fields, `open`, `include` and `with` only work with records.

```cute fragment
open import Builtin.Nat

wrong (n : ℕ) : ℕ
wrong => n.size
```

## Commands

### C0701

**`#refuse` found no error**

The statement below `#refuse` is correct. If this is what you want,
remove the `#refuse`.

```cute fragment
open import Builtin.Nat

#refuse
  number : ℕ
  number => 3
```

### C0702

**Cannot be computed**

`#normal` and `#write` cannot use a definition that has an error.
`#write` also needs a string that computes to its characters, so the
string cannot depend on a postulate.

```cute fragment
open import Builtin.String

postulate greeting : String

#write greeting to "greeting.txt"
```

### C0703

**Cannot be extracted**

The message names the function and explains which part of it cannot be
translated to heff. See [Translating to heff](extraction.md).

```cute fragment
open import Builtin.Path
open import Builtin.Nat

there : ℕ ≡ ℕ
there => refl

moved (n : ℕ) : ℕ
moved => transp (λ i → there i) 0 n

#extract moved as Moved to "moved.hf"
```

### C0704

**Cannot be accelerated**

`accelerate` only accepts a function on numerals that computes the same as
the built-in operation. The message says what differs.

```cute fragment
open import Builtin.Nat

second : ℕ → ℕ → ℕ
second n m => m

accelerate second addition
```

### C0801

**Unfilled holes**

A definition still has holes. cute shows each hole with its goal instead
of this error, so you should not see this code.

## The kernel

### C0901

**Rejected by the kernel**

The kernel checks every finished definition again, and it rejected one that
the rest of cute had accepted. This should not happen. Please [report
it](https://github.com/0xfe-project/cute/issues) and include the file.

### C0902

**Internal error**

This is a bug in cute, not in your file. Please [report
it](https://github.com/0xfe-project/cute/issues) and include the file.

## Files and packages

An error in a `cute.mod` shows the line. Other errors in this section are not
about a line of a file, so they are printed without `FILE:ROW:COLUMN`.

### C1001

**File cannot be read**

The file does not exist, or you are not allowed to read it.

### C1002

**Invalid package name or version**

A package name consists of parts separated by `/`, such as `std` or
`example.org/name`. A part can contain letters, digits, `.`, `-`, `_` and
`~`, but cannot start with `.` or `-`. A version consists of three numbers,
such as `1.2.0`.

```
package example.org/proofs
cute new
```

### C1003

**Unknown line in cute.mod**

The message lists the lines that are allowed. See [What cute.mod
says](packages.md#what-cutemod-says).

```
package example.org/proofs
cute 0.1.0
needs example.org/tools
```

### C1004

**Missing or repeated line in cute.mod**

`package` and `cute` must each appear exactly once. A package can only be
required once, and replaced once.

```
package example.org/proofs
```

### C1005

**cute is too old**

The package needs a newer version of cute than the one you are using.

```
package example.org/proofs
cute 1000.0.0
```

### C1006

**No package here**

`cute get` and `cute sync` only work in a directory with a `cute.mod`, or
below one. `cute init` writes a `cute.mod`.

### C1007

**Package not fetched**

`cute check` does not download anything. Run `cute sync` first.

### C1008

**Package does not match cute.sum**

The contents of a required package are not the ones recorded in `cute.sum`.
If the message says that a tag was moved, the authors of the package changed
a version after it was released. If you trust the change, delete the line of
that package from `cute.sum` and run `cute sync` again.

### C1009

**Package cannot be fetched**

The message ends with what git reported. Check the name and the version of
the package, and your connection. Version `0.1.0` of a package is the git tag
`v0.1.0`.

### C1010

**Package required from two places**

All packages in a project must agree on where a package comes from. Change
one of the `require` lines, or use `replace`.

### C1011

**Package with another name**

The `cute.mod` of the required package gives a different name from the one in
your `require` line. The help shows the line to write.

## Contracts

These errors are about the [contracts](contracts.md) in C and heff files.
Contracts can also have errors from the sections above, such as C0005 or
C0201.

### C1101

**Not supported in a contract**

cute reads a part of C, of heff and of ACSL. The message says what is not
supported.

```c
/*@ assigns \nothing; */
long next(int x);
```

### C1102

**Wrong kind of value in a contract**

For example, a pointer was used where a number is expected, or a number was
used as a statement.

```c
/*@ assigns \nothing;
    ensures \result == p; */
int first(const int *p);
```

### C1103

**No such result or earlier state**

`\result` can only be used in `ensures`, and only if the function returns
something. If a heff function returns several results, write `\result.1`,
`\result.2` and so on. `\old` and `\at` can only be used in the `ensures` of a
C function.

```c
/*@ requires \result == 0;
    assigns \nothing; */
int zero(void);
```

### C1104

**Contract without a matching function**

A contract must be directly above a function, and cute must be able to read
the type of that function and the names of its arguments.

```c
/*@ assigns \nothing; */
int next(int);
```

### C1105

**Missing `assigns`**

The contract of a C function must say which memory the function changes.

```c
/*@ requires 0 < x; */
int next(int x);
```

### C1106

**Name that cannot be used in a contract**

Two arguments have the same name, a variable has the name of another one, or
the name already has a meaning in cute, such as `int32`.

```c
/*@ assigns \nothing; */
int same(int x, int x);
```

### C1107

**Second contract for a function**

Put all clauses into one contract.

```haskell
{-@ requires 0 < 1; -}
{-@ ensures 0 < 1; -}
one : Int
```
