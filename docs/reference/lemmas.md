---
title: Lemmas and eliminators
---

A term after `<=` that is not one of the
[other rules](clauses.md) is a lemma that is used to prove the goal. cute
matches the conclusion of the lemma with the goal. Every premise that this
does not determine needs a clause below, named after the parameter. Such a
clause lists all the arguments again, followed by the arguments of the
premise it proves.

`isProp-sigma` has two premises: `h` says that the first part of the pair
is a proposition, and `k` says the same for the second part:

```cute
open import Builtin.Path
open import Builtin.Nat
open import Builtin.Unit
open import Builtin.HLevel

open ℕ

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

## Your own eliminators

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
