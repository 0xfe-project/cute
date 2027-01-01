---
title: Proving with holes
---

The [previous page](first-proof.md) showed a finished proof, but not how to
find one. This page proves the same fact again, starting from an unfinished
definition. At each step, cute tells you what is still missing.

## A package

This page uses the
[standard library](https://0xfe-project.github.io/cute-std/), which is a
package of its own. To use it, make a directory for your proofs and turn it
into a package too:

```sh
mkdir proofs
cd proofs
cute init
cute sync
```

`cute init` writes a file `cute.mod`, which says that your package requires
the standard library, and `cute sync` downloads it. Put your files in the new
directory `lib`. `cute check` without a file name then checks all of them.
[Packages](../reference/packages.md) describes the details.

## Leaving a hole

If you do not know yet what to write somewhere, write `?` and a name. This
is called a hole:

```cute fragment
open import Builtin.Path
open import Builtin.Nat
open import Cute.Reasoning.Path

open ℕ

double : ℕ → ℕ
double n <= elim n
  zero => zero
  (suc n) => suc (suc (double n))

double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum n <= elim n
  zero => refl
  (suc n) => ?step
```

`cute check` then prints the hole and the variables that you can use there.
The last line, after the colon, is the goal: the type of the term that has
to replace the hole.

```text
Double.ct:15:14: ?step
  n : ℕ
  : double (suc n) ≡ suc n + suc n
```

A file with holes is not finished, so `cute check` does not accept it yet.
But it checks everything else in the file as usual.

Sometimes only one term can replace a hole, because the goal around it
determines the value. cute then prints this term below the goal, for example
`found: n`, but still leaves it to you to write it. If you want cute to fill in
the value itself, write `_` instead of a hole.

## Filling it in steps

By the definition of `double`, the left side of the goal is
`suc (suc (double n))`. By induction we know that `double n` equals `n + n`,
so a good intermediate step is `suc (suc (n + n))`. We can write this down
as a chain of equalities. Each line of the chain is a term, and between `≡⟨`
and `⟩` is the proof that it equals the term on the next line. For now,
these proofs are holes too:

```cute fragment
  (suc n) =>
    suc (suc (double n)) ≡⟨ ?induction ⟩
    suc (suc (n + n))    ≡⟨ ?move ⟩
    suc n + suc n        ∎
```

Now there are two smaller goals instead of one:

```text
Double.ct:16:29: ?induction
  n : ℕ
  : suc (suc (double n)) ≡ suc (suc (n + n))
Double.ct:17:29: ?move
  n : ℕ
  : suc (suc (n + n)) ≡ suc n + suc n
```

The first goal is the statement of `double-is-sum n`, with two `suc` added
on both sides. `ap f p` applies the function `f` to both sides of the
equality `p`. The function we need here is `suc (suc ◌)`, where `◌` marks
the place of the argument. It is short for `λ x → suc (suc x)`.

In the second goal, `suc n + suc n` computes to `suc (n + suc n)`. The
library has a lemma `add-suc n n : n + suc n ≡ suc (n + n)`. We reverse it
with `⁻¹` and apply `suc` to both sides. With both holes filled, the file is
complete:

```cute
open import Builtin.Path
open import Builtin.Nat
open import Cute.Reasoning.Path

open ℕ

double : ℕ → ℕ
double n <= elim n
  zero => zero
  (suc n) => suc (suc (double n))

double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum n <= elim n
  zero => refl
  (suc n) =>
    suc (suc (double n)) ≡⟨ ap (suc (suc ◌)) (double-is-sum n) ⟩
    suc (suc (n + n))    ≡⟨ ap suc (add-suc n n ⁻¹) ⟩
    suc n + suc n        ∎
```

This is the same argument as on the previous page, but now you can see every
intermediate term. If one of the steps is wrong, cute reports the error on
the line of that step.

## Asking without editing

So far, we changed the file and checked it again after each step. An editor
can try things out without changing the file. For this there is
`cute serve`, which keeps a file loaded and answers questions about its
holes. Here is a session for the file above with its first hole, `?step`.
The lines that begin with `>` are the questions:

```text
> (type 1 "double-is-sum n")
(type "double n ≡ n + n")
> (try 1 "double-is-sum n")
(wrong "double n\n  is not equal to\n  double (suc n)" (code "C0301"))
> (try 1 "ap suc ?inner")
(fits (hole 2 "inner" …))
```

`type` returns the type of a term, using the variables available at the
hole. `try` tells you whether a term fits the hole, and if not, why. The
term may contain new holes, as `?inner` in the last question, and these are
then left to fill. There is also `refine`, which lists the cases that remain
after a rule such as `<= elim n`. [Server for editors](../reference/server.md)
describes all the questions.

You can now find proofs with the lemmas of the library. The next page,
[Paths and shapes](paths.md), explains what `refl`, `ap`, `⁻¹` and `∙`
really are.
