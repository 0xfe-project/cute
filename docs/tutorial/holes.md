---
title: Proving with holes
---

The [first proof](first-proof.md) was shown finished. This page finds
one for the same fact, starting from an empty definition and letting
cute say at each point what is missing.

## Leaving a hole

Where you do not know what to write yet, write `?` and a name:

```cute fragment
open import Cute.Path
open import Cute.Data.Nat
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

`cute check` then prints the hole, the variables you can use there, and
after the last colon the type of what has to go in it:

```text
Double.ct:15:14: ?step
  n : ℕ
  : double (suc n) ≡ suc n + suc n
```

The file does not hold while it has holes, but everything else in it is
checked as usual.

## Filling it in steps

By the definition of `double`, the left side is `suc (suc (double n))`.
We already know that `double n` is `n + n`, so a natural place to pass
through is `suc (suc (n + n))`. A chain writes this down. Each line is a
term, and between `≡⟨` and `⟩` stands the proof that it equals the next
one. For now those are holes too:

```cute fragment
  (suc n) =>
    suc (suc (double n)) ≡⟨ ?induction ⟩
    suc (suc (n + n))    ≡⟨ ?move ⟩
    suc n + suc n        ∎
```

One question has become two smaller ones:

```text
Double.ct:16:29: ?induction
  n : ℕ
  : suc (suc (double n)) ≡ suc (suc (n + n))
Double.ct:17:29: ?move
  n : ℕ
  : suc (suc (n + n)) ≡ suc n + suc n
```

The first is `double-is-sum n` with two `suc` around both sides.
`ap f p` applies the function `f` to both sides of `p`, and
`λ k → suc (suc k)` is the function that puts two `suc` around its
argument.

For the second, `suc n + suc n` computes to `suc (n + suc n)`. The
library has `add-suc n n : n + suc n ≡ suc (n + n)`. Turn it around with
`⁻¹` and put one `suc` around it:

```cute
open import Cute.Path
open import Cute.Data.Nat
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
    suc (suc (double n)) ≡⟨ ap (λ k → suc (suc k)) (double-is-sum n) ⟩
    suc (suc (n + n))    ≡⟨ ap suc (add-suc n n ⁻¹) ⟩
    suc n + suc n        ∎
```

This is the first proof again, with the terms it passes through written
out. If one step is wrong, the error is reported on that line.

## Asking without editing

An editor can do the same without changing the file. `cute serve` keeps
the file loaded and answers questions about its holes. With `?step`
still in place, a session looks like this, where the lines with `>` are
the questions:

```text
> (type 1 "double-is-sum n")
(type "double n ≡ n + n")
> (try 1 "double-is-sum n")
(wrong "double n\n  is not\n  double (suc n)")
> (try 1 "ap suc ?inner")
(fits (hole 2 "inner" …))
```

`type` gives the type of a term at the hole. `try` says whether a term
fits there, and if not, why; a term with a hole of its own may fit and
leave that hole to fill. There is also `refine`, which lists the cases
that a rule such as `<= elim n` would leave. All the questions are in
[Talking to cute](../reference/server.md).

Next, [Paths and shapes](paths.md) looks inside `refl`, `ap`, `⁻¹` and
`∙`.
