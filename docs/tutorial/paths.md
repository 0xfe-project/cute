---
title: Paths and shapes
---

The proofs so far were put together from `refl`, `ap`, `⁻¹` and `∙`.
None of these is built into cute. This page defines each of them, which
takes one idea: a proof that two things are equal is a path from one to
the other.

## Equality is a path

Picture a line with two ends, `0` and `1`. cute calls it the interval,
`𝕀`. A proof of `a ≡ b` is a function `p` that gives a point `p i` for
every place `i` on that line, with `p 0` equal to `a` and `p 1` equal to
`b`:

```tikzcd
a \arrow[rr, "p\,i"] && b
```

To prove an equality, then, take an `i` and say which point is there. At
the two ends the answer has to compute to the two sides of the equality,
and cute checks that it does.

The simplest path never moves. This is `refl`:

```cute
open import Cute.Path
open import Cute.Data.Nat

open ℕ

same {A : Type ℓ} (a : A) : a ≡ a
same i => a
```

If `p` goes from `a` to `b`, applying `f` to each of its points gives a
path from `f a` to `f b`. This is `ap`:

```cute
mapped {A : Type ℓ} {B : Type ℓ'} (f : A → B) {a b : A} (p : a ≡ b) : f a ≡ f b
mapped i => f (p i)
```

For `⁻¹`, walk along `p` from the other end. `~ i` is the place opposite
to `i`, so `~ 0` is `1` and `~ 1` is `0`:

```cute
backwards {A : Type ℓ} {a b : A} (p : a ≡ b) : b ≡ a
backwards i => p (~ i)
```

You can check it as cute does, by putting in the ends: at `0` it is
`p 1`, which is `b`, and at `1` it is `p 0`, which is `a`.

## Boxes

That leaves `∙`, which joins a path from `a` to `b` with one from `b` to
`c`. No single point of `p` or `q` will do as the answer here, because
the new path has to use both. Instead we describe three sides of a
square and let cute supply the fourth:

```tikzcd
[sep=large]
a \arrow[r, dashed] & c \\
a \arrow[u, equal] \arrow[r, "p"'] & b \arrow[u, "q"']
```

The bottom is `p`. The left side stays at `a`, and the right side
follows `q` from `b` to `c`. The top, dashed, is the path we want. Such
a square without its top is called a box, and the top is its lid:

```cute
joined {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c
joined i <= box
  i = 0 ↦ refl
  i = 1 ↦ q
  ────────────
  p i
```

Below the line is the bottom of the box. Above it are the sides: the
left one, where `i` is `0`, and the right one, where `i` is `1`. You can
type `___` for the line, and `cute fmt` draws it in full.

That is everything the first proof used. The chains of the
[previous page](holes.md#filling-it-in-steps) are nothing new either:
each `≡⟨ p ⟩` joins `p` to the rest with `∙`.

## Equal functions and pairs

Seeing equality as a path makes some proofs very short. Suppose `f x`
and `g x` are equal for every `x`. To show that `f` and `g` themselves
are equal, we need a function for each `i`, and `λ x → h x i` is one:

```cute
pointwise {A : Type ℓ} {B : Type ℓ'} {f g : A → B} (h : (x : A) → f x ≡ g x) : f ≡ g
pointwise i x => h x i
```

The library calls this `funExt`. With it, what we proved about each
`double n` becomes a statement about `double` as a whole:

```cute
double : ℕ → ℕ
double n <= elim n
  zero => zero
  (suc n) => suc (suc (double n))

double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum n <= elim n
  zero => refl
  (suc n) => ap suc (ap suc (double-is-sum n) ∙ add-suc n n ⁻¹)

double-is-adding : double ≡ (λ n → n + n)
double-is-adding => funExt double-is-sum
```

Pairs work the same way. A path between two pairs is a pair for each
`i`, and `<= split` asks for its two parts separately:

```cute
by-parts {A : Type ℓ} {B : Type ℓ'} (u v : A × B) (first : u.1 ≡ v.1) (second : u.2 ≡ v.2) : u ≡ v
by-parts i <= split
  i .1 => first i
  i .2 => second i
```

## Paths whose type changes

`a ≡ b` only makes sense when `a` and `b` have the same type. Sometimes
they almost do. `Vector A n` is the type of lists of length `n`. If `v`
has length `n + 0` and `w` has length `n`, their types differ, even
though the two lengths can be proved equal, and `v ≡ w` is refused.

`PathP` allows the type to change along the way. Its first argument
gives the type at each `i`; the other two are the ends. Here `e` proves
the lengths equal, so at `i` the length is `e i`:

```cute
open import Cute.Data.Vector

same-entries {A : Type ℓ} {m n : ℕ} (e : m ≡ n) (v : Vector A m) (w : Vector A n) : Type ℓ
same-entries => PathP (λ i → Vector A (e i)) v w
```

These paths are written like any others. If `v` and `w` are equal in
this sense, they stay equal with one more entry `a` in front. At each
`i`, `same i` is a vector, and we put `a` before it:

```cute
longer {A : Type ℓ} {m n : ℕ} (e : m ≡ n) (a : A) {v : Vector A m} {w : Vector A n}
  (same : same-entries e v w)
  : same-entries (ap suc e) (a ∷ v) (a ∷ w)
longer i => a ∷ same i
```

The library uses this idea to prove
[`append-empty`](../api/Cute/Data/Vector.md#append-empty): adding an
empty vector at the end changes nothing.

When the type does not depend on `i`, `PathP` is ordinary equality:
`a ≡ b` is short for `PathP (λ i → A) a b`.

## Shapes

Constructors of a type usually make points. They can also make paths.
The circle has one point, `base`, and one path that leaves `base` and
comes back to it:

```cute
data Circle : Type 0 where
  base : Circle
  loop : (i : 𝕀) → Circle [ i = 0 ↦ base | i = 1 ↦ base ]
```

The brackets say where the path is at its ends. A function out of the
circle has a case for the point and a case for the path. This one goes
around the other way:

```cute
around : Circle → Circle
around c <= elim c
  base => base
  (loop i) => loop (~ i)
```

`loop` is not `refl`: there is no way to shrink it to a point. The
library proves more than that. The paths from `base` to itself
correspond exactly to the integers, which count how often a path goes
around ([`Cute.HITs.Circle`](../api/Cute/HITs/Circle.md)).

## Equal types

Types can be equal too, and a path between two types carries the
elements of one to the other. This is `transport`:

```cute
carried {A B : Type ℓ} (p : A ≡ B) (a : A) : B
carried => transport p a
```

Such paths come from equivalences, which are functions that can be
undone. [`Cute.Univalence`](../api/Cute/Univalence.md) turns every
equivalence into a path, and `transport` along that path computes by
applying the function.

## Where to go next

- [The interval](../reference/interval.md) shows what else can be done
  with places, such as filling a square from a single path.
- [Reasoning](../reference/reasoning.md) has chains for other relations,
  such as `≤` and equivalence.
- [Functions of C](contracts.md) uses proofs to check programs.
