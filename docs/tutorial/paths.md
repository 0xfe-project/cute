---
title: Paths and shapes
---

The proofs on the previous pages were built from `refl`, `ap`, `⁻¹` and `∙`.
None of these is built into cute. On this page we define each of them
ourselves. All the definitions rest on one idea: a proof that two things are
equal is a path from one to the other. In the second half of the page, the
same idea gives us equalities between functions, pairs, and even types.

## Equality is a path

Picture a line with two ends, called `0` and `1`. In cute, this line is the
interval `𝕀`. A proof of `a ≡ b` is a function `p` on the interval. For
every point `i` of the interval, it returns a value `p i`, such that `p 0`
is `a` and `p 1` is `b`:

```tikzcd
a \arrow[rr, "p\,i"] && b
```

So to prove an equality, you define a function that takes an `i` and returns
a value. At `0` and `1`, this value must compute to the two sides of the
equality, and cute checks that it does.

The simplest path is constant: it returns the same value for every `i`. This
is `refl`:

```cute
open import Builtin.Path
open import Builtin.Nat

open ℕ

same {A : Type ℓ} (a : A) : a ≡ a
same i => a
```

If `p` is a path from `a` to `b`, we can apply a function `f` to every value
along it. The result is a path from `f a` to `f b`. This is `ap`:

```cute
mapped {A : Type ℓ} {B : Type ℓ'} (f : A → B) {a b : A} (p : a ≡ b) : f a ≡ f b
mapped i => f (p i)
```

To reverse a path, which is what `⁻¹` does, we follow `p` from its other
end. The operation `~` flips the interval, so `~ 0` is `1` and `~ 1` is `0`:

```cute
backwards {A : Type ℓ} {a b : A} (p : a ≡ b) : b ≡ a
backwards i => p (~ i)
```

You can check the ends in the same way as cute: for `i = 0` the result is
`p 1`, which is `b`, and for `i = 1` it is `p 0`, which is `a`.

## Boxes

The last of the four is `∙`, which joins a path `p` from `a` to `b` and a
path `q` from `b` to `c`. This one is harder. The definitions above returned
a value of `p` at some point, but the new path has to use both `p` and `q`.
For this there is another way to define a path: we give three sides of a
square, and cute constructs the fourth.

```tikzcd
[sep=large]
a \arrow[r, dashed] & c \\
a \arrow[u, equal] \arrow[r, "p"'] & b \arrow[u, "q"']
```

The bottom of the square is `p`. The left side is constant at `a`, and the
right side is `q`, from `b` to `c`. The dashed line at the top is the path
we want. A square without its top is called a box, and in cute it is written
with the rule `<= box`:

```cute
joined {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c
joined i <= box
  i = 0 ↦ refl
  i = 1 ↦ q
  ────────────
  p i
```

The bottom of the box is written below the line. The sides are written above
it: first the left side, where `i` is `0`, and then the right side, where
`i` is `1`. You can type `___` for the line, and `cute fmt` draws it at full
width.

We have now defined everything that the first proof used. The chains on the
[previous page](holes.md#filling-it-in-steps) do not need anything new
either: each `≡⟨ p ⟩` uses `∙` to join `p` to the rest of the chain.

## Equal functions and pairs

Since equalities are paths, some facts about equality become very easy to
prove. Suppose that `h x` proves `f x ≡ g x` for every `x`, and we want to
prove that the functions `f` and `g` themselves are equal. Then we need a
path of functions, that is, a function for each `i`. We can take the one
that maps `x` to `h x i`:

```cute
pointwise {A : Type ℓ} {B : Type ℓ'} {f g : A → B} (h : (x : A) → f x ≡ g x) : f ≡ g
pointwise i x => h x i
```

In the library, this is called `funExt`, for function extensionality. With
it, our theorem about `double n` for every `n` becomes an equality between
two functions:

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

Pairs work in the same way. A path between two pairs gives a pair for each
`i`. The rule `<= split` lets us define the two parts of that pair
separately:

```cute
by-parts {A : Type ℓ} {B : Type ℓ'} (u v : A × B) (first : u.1 ≡ v.1) (second : u.2 ≡ v.2) : u ≡ v
by-parts i <= split
  i .1 => first i
  i .2 => second i
```

## Paths whose type changes

In all the paths so far, every value had the same type. `a ≡ b` only makes
sense if `a` and `b` have the same type. This can be too strict. For
example, `Vector A n` is the type of lists of length `n`. If `v` has length
`n + 0` and `w` has length `n`, then their types are different, and cute
rejects `v ≡ w`, even though we can prove that the two lengths are equal.

For this case there is `PathP`, a path whose type can change along the way.
Its first argument gives the type at each `i`, and the other two arguments
are the ends of the path. Below, `e` proves that the two lengths are equal,
so the vector at `i` has length `e i`:

```cute
open import Cute.Data.Vector

same-entries {A : Type ℓ} {m n : ℕ} (e : m ≡ n) (v : Vector A m) (w : Vector A n) : Type ℓ
same-entries => PathP (λ i → Vector A (e i)) v w
```

You define these paths like any other path. For example, if `v` and `w` are
equal in this sense, they are still equal after we add the same entry `a` in
front of both. At each `i`, `same i` is a vector, and we add `a` in front of
it:

```cute
longer {A : Type ℓ} {m n : ℕ} (e : m ≡ n) (a : A) {v : Vector A m} {w : Vector A n}
  (same : same-entries e v w)
  : same-entries (ap suc e) (a ∷ v) (a ∷ w)
longer i => a ∷ same i
```

In the library, [`append-empty`](https://0xfe-project.github.io/cute-std/api/cute/data/vector/#append-empty) is
a theorem of this kind. It says that appending an empty vector to `v` gives
`v` again.

Ordinary equality is a special case of `PathP`, in which the type does not
depend on `i`: `a ≡ b` is short for `PathP (λ i → A) a b`.

## Shapes

So far we have constructed paths in types that already existed. A data type
can also have paths of its own: besides ordinary constructors, which give
elements, it can have constructors that give paths between them. An example
is the circle. It has one point, `base`, and one path that starts at `base`
and returns to it:

```cute
data Circle : Type 0 where
  base : Circle
  loop : (i : 𝕀) → Circle [ i = 0 ↦ base | i = 1 ↦ base ]
```

The part in brackets says what `loop i` is at the two ends of the interval.
A function on the circle needs a case for the point and a case for the path.
This one reverses the direction of the loop:

```cute
around : Circle → Circle
around c <= elim c
  base => base
  (loop i) => loop (~ i)
```

`loop` and `refl` are both paths from `base` to `base`, but they are not
equal, because `loop` goes around the circle and `refl` does not. The
library proves more than that: the paths from `base` to itself correspond
exactly to the integers, which count how many times a path goes around (see
[`Cute.HITs.Circle`](https://0xfe-project.github.io/cute-std/api/cute/hits/circle/)).

## Equal types

Types are themselves elements of a type, `Type ℓ`, so there can also be
paths between types. If we have a path from `A` to `B`, we can turn every
element of `A` into an element of `B`. This is called `transport`:

```cute
carried {A B : Type ℓ} (p : A ≡ B) (a : A) : B
carried => transport p a
```

Paths between types come from equivalences, which are functions with an
inverse. [`Cute.Univalence`](https://0xfe-project.github.io/cute-std/api/cute/univalence/) turns every
equivalence into a path. `transport` along such a path computes: it applies
the function of the equivalence.

## Where to go next

- [Functions of C](contracts.md), the last page of the tutorial, uses proofs
  to check calls of C functions.
- [The interval](../reference/interval.md) describes the other operations on
  the interval, and how to construct squares from paths.
- [How to use `Cute.Reasoning`](https://0xfe-project.github.io/cute-std/reference/reasoning/) describes chains
  for other relations, such as `≤` and equivalence of types.
