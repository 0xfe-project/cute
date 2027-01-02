---
title: Data types
---

A data type is defined by its constructors. Every element of the type is made
by one of them:

```cute
open import Builtin.Path
open import Builtin.Nat

data Colour : Type 0 where
  red green blue : Colour

data Tree (A : Type ℓ) : Type ℓ where
  leaf : Tree A
  node : (left : Tree A) (value : A) (right : Tree A) → Tree A
```

- Constructors with the same type can share a line, like `red green blue`.
- Parameters come after the name of the type, as in `Tree (A : Type ℓ)`. They
  are implicit arguments of each constructor.
- The type of a constructor can mention the type itself, but not to the left of
  an arrow inside an argument.
- `data Empty : Type 0`, without `where`, is a type without constructors.
- The type is a [namespace](modules.md#namespaces) that contains its
  constructors, so the full name of `leaf` is `Tree.leaf`.

To use an element, [match on it](clauses.md) with `elim`:

```cute
size {A : Type ℓ} : Tree A → ℕ
size t <= elim t
  leaf => 0
  (node l a r) => suc (size l ℕ.+ size r)
```

## Paths as constructors

A constructor can also take points of the interval. It then gives a path
between elements. The part in brackets says what the constructor is at the ends
of that path:

```cute
data Circle : Type 0 where
  base : Circle
  loop : (i : 𝕀) → Circle [ i = 0 ↦ base | i = 1 ↦ base ]

backwards : Circle → Circle
backwards c <= elim c
  base => base
  (loop i) => loop (~ i)
```

A clause for such a constructor must give the right values at the ends. Here,
`loop (~ i)` is `base` for `i = 0` and for `i = 1`, as the clause for `base`
requires. A constructor with two points of the interval gives a square, and so
on.

A constructor can also take elements of the type and connect them. In
`Squashed A`, any two elements are equal:

```cute
data Squashed (A : Type ℓ) : Type ℓ where
  inside : (a : A) → Squashed A
  squash : (x y : Squashed A) (i : 𝕀) → Squashed A [ i = 0 ↦ x | i = 1 ↦ y ]
```

[Paths and shapes](../tutorial/paths.md#shapes) introduces these types step by
step.

## Indices

An argument of a type is called an index if the constructors use the type with
different values for it. It is written like a parameter, and cute finds out
which arguments are indices. A constructor cannot fix the value of an index
directly. It takes an equation instead:

```cute
data Below (n : ℕ) : Type 0 where
  first : (m : ℕ) (p : n ≡ suc m) → Below n
  next : (m : ℕ) (p : n ≡ suc m) (k : Below m) → Below n

position : (n : ℕ) → Below n → ℕ
position n k <= elim k
  n (first m p) => 0
  n (next m p k) => suc (position m k)
```

`Below n` is the type of the numbers below `n`. `next` takes an element of
`Below m` for another number `m`, so `n` is an index. In the library,
[`Vector`](https://0xfe-project.github.io/cute-std/api/cute/data/vector/) is
defined in this way.

Types that refer to each other are not supported directly: see
[Recursion](clauses.md#recursion).
