---
title: The interval
---

The interval `𝕀` is what paths are drawn on. It has two ends, `0` and
`1`, and a path is a function of a place `i` on it:

```tikzcd
a \arrow[rr, "p\,i"] && b
```

`p : a ≡ b` says that `p 0` is `a` and `p 1` is `b`. The two hold by
computing, with nothing to prove.

A place is not a number. You cannot ask whether `i` is `0`, nor take a
half of it. All you can do is go to an end, name a place, and combine
places with `~`, `∧` and `∨`.

## The way back

`~ i` runs from `1` to `0` while `i` runs from `0` to `1`. Put it in a
path, and the path is walked backwards:

```tikzcd
b \arrow[rr, "p\,(\sim i)"] && a
```

```cute
open import Cute.Path

backwards {A : Type ℓ} {a b : A} (p : a ≡ b) : b ≡ a
backwards i => p (~ i)
```

To see that it is right, put in the ends: at `0` it is `p 1`, which is
`b`, and at `1` it is `p 0`, which is `a`. Every definition on this page
is checked this way, by you and by cute.

## Squares from one path

With two places there is a square. Let `i` go right and `j` go up. A
point of `A` for each `i` and `j` fills it, and its four edges are what
is left when one of them is at an end.

`i ∧ j` is the lesser of the two. If either is `0` it is `0`, and if one
is `1` it is the other:

```tikzcd
[sep=large]
{} &[-1.5em] a \arrow[r, "p\,i"] \arrow[rd, phantom, "p\,(i \wedge j)"] & b \\
{} \arrow[u, dotted, "j"] & a \arrow[u, equal] \arrow[r, equal] & a \arrow[u, "p\,j"'] \\[-1.5em]
& {} \arrow[r, dotted, "i"'] & {}
```

Read it from the bottom up: a path that stands still at `a` grows until
it is all of `p`.

```cute
growing {A : Type ℓ} {a b : A} (p : a ≡ b)
  : PathP (a ≡ p ◌) refl p
growing j i => p (i ∧ j)
```

`(a ≡ p ◌)` is short for `(λ j → a ≡ p j)`: the `◌` is what is still to
be given. So this is a path of paths, whose right end goes along `p`.
`j` comes first, though it goes up: it says which of the paths from left
to right, from `refl` at the bottom to `p` at the top, and then `i` says
where on it.

`i ∨ j` is the greater. If either is `1` it is `1`, and if one is `0` it
is the other:

```tikzcd
[sep=large]
{} &[-1.5em] b \arrow[r, equal] \arrow[rd, phantom, "p\,(i \vee j)"] & b \\
{} \arrow[u, dotted, "j"] & a \arrow[u, "p\,j"] \arrow[r, "p\,i"'] & b \arrow[u, equal] \\[-1.5em]
& {} \arrow[r, dotted, "i"'] & {}
```

This time all of `p` is at the bottom, and it shrinks until it stands
still at `b`.

```cute
shrinking {A : Type ℓ} {a b : A} (p : a ≡ b)
  : PathP (p ◌ ≡ b) p refl
shrinking j i => p (i ∨ j)
```

## Finding the one you want

Write down what each edge has to be, and compare it with this table:

|             | `i = 0` | `i = 1` | `j = 0`   | `j = 1`   |
| ----------- | ------- | ------- | --------- | --------- |
| `p (i ∧ j)` | `a`     | `p j`   | `a`       | `p i`     |
| `p (i ∨ j)` | `p j`   | `b`     | `p i`     | `b`       |
| `p (~ i)`   | `b`     | `a`     | `p (~ i)` | `p (~ i)` |

They combine. `p (~ i ∧ j)` has `p j` on the left and `a` on the right,
which is the square of `∧` turned over.

What none of them can do is join two different paths. For that a square
is put together from its edges, with a [box](paths.md#boxes).

## The laws

These hold by computing:

- `0 ∧ i` is `0`, and `1 ∧ i` is `i`.
- `0 ∨ i` is `i`, and `1 ∨ i` is `1`.
- `~ (~ i)` is `i`, and `~ (i ∧ j)` is `~ i ∨ ~ j`.

One that you may expect does not: `i ∧ ~ i` is not `0`. It is `0` at
both ends, but `i` may be anywhere between, so `p (i ∧ ~ i)` goes out
from `a` and comes back.

```cute
out-and-back {A : Type ℓ} {a b : A} (p : a ≡ b) : a ≡ a
out-and-back i => p (i ∧ ~ i)
```

## Where a place is at an end

`i = 0 ↦ u` says what something is where `i` is at `0`. The walls of a
box are written so, and so are the ends of a path in a
[shape](paths.md#shapes).

`transp A r a` takes a place as well: where `r` is `1` it leaves `a` as
it is. [Built in](../api/Built-in.md) draws it.
