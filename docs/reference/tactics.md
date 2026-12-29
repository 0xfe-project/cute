---
title: Tactics
---

A tactic finds a proof where it is used. It is written in cute, as a
function from what it is given to a [`Tactic`](../api/Cute/Tactic.md), and
marked by `tactic` where it is made:

```cute
open import Cute.Data.Bool
open import Cute.Data.List
open import Cute.Data.String
open import Cute.Quoted
open import Cute.Tactic

found-among : List Given → Quoted → Tactic
found-among others a <= elim others
  [ ] a => failed [ words "nothing in scope is of type\n  " , term a ]
  ((t , b) ∷ others) a =>
    ask (same a b) (λ found → choose found (done t) (found-among others a))

tactic assumption : List Given → Tactic
assumption given => ask goal (λ a → ask hypotheses (λ around → found-among around a))

first {A B : Type 0} (a : A) (b : B) : A
first => assumption
```

`assumption p q` gives the tactic `p` and `q`, each with its type. A
tactic stands only where the type of what it is to prove is known.

## What a tactic does

| `Tactic`               |                                                                        |
| ---------------------- | ---------------------------------------------------------------------- |
| `done proof`           | gives the proof                                                        |
| `failed why`           | gives up, and says why with words and terms                            |
| `ask q next`           | asks `q`, and goes on with the answer                                  |
| `under x a inner next` | goes on as `inner` with one more variable, and gives `next` the function |

| `Question`     | Answer                                                              |
| -------------- | ------------------------------------------------------------------- |
| `goal`         | the type of what is to be proved                                    |
| `hypotheses`   | what is in scope, the nearest first, each with its type             |
| `type-of t`    | the type of `t`, or `none`                                          |
| `unfolded t`   | `t` with the definition at its head unfolded, or `none`             |
| `same a b`     | whether `a` and `b` are equal by computing                          |

A tactic may ask 10000 questions. `unfolded` also opens what is `opaque`.

The proof is checked where the tactic is used, and by the kernel with the
rest of the definition. A tactic that is wrong can refuse what is right,
but proves nothing false.

## Terms as data

[`Quoted`](../api/Cute/Quoted.md) is a term as data. Variables are counted
from the nearest. A definition is `global` with its full name, such as
`"Cute.Path.ap"`, and its levels. Everything else is a `former`
applied to its parts: `a × b` is `pair-type` applied to `a` and to an
abstraction over `b`. A constructor takes the parameters of its type, then
its arguments. Hidden arguments are written out.
