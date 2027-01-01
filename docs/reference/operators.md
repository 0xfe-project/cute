---
title: Operators
---

`◌` marks where the arguments of an operator go, as in `◌+◌`.

An operator is an ordinary definition with such a name:

```cute
open import Builtin.Nat

left ◌⊕◌ stronger than ◌≡◌

◌⊕◌ : ℕ → ℕ → ℕ
m ⊕ n => suc (m ℕ.+ n)
```

The name can have several parts and arguments, as in `if◌then◌else◌`. Without
arguments, write the whole name, such as `◌⊕◌`.

## Precedence

You declare how strongly an operator binds by comparing it with other
operators, or with a named order:

```cute fragment
order addition
order multiplication stronger than addition

left ◌+◌ ◌-◌ in addition
left ◌*◌ in multiplication
right ◌∷◌ weaker than addition
```

- The relation is not transitive: `a` stronger than `b` and `b` stronger
  than `c` does not say anything about `a` and `c`.
- An expression that can be read in more than one way, or in none, is an
  error.
- `≡`, `×` and `→` are weaker than every other operator by default. An
  operator that you declare weaker than one of these three is also weaker
  than every other operator by default. To use it together with the
  remaining two, declare how it relates to them, as in
  `right ¬◌ weaker than ◌≡◌, stronger than ◌×◌ ◌→◌`.
- A precedence belongs to the symbol, not to one definition. If ℕ and ℤ both
  have `◌+◌`, what is declared for either of them applies to every `+`. If two
  declarations contradict each other, you only need brackets where an
  expression can be read in more than one way.
- Every operator of an imported module can be parsed, even if its namespace is
  not open. Which definition it means is decided like for any other name:
  `three : ℕ` can be defined by `three => 1 + 2`, because the type `ℕ` is known.

There are more examples in
[`test/Programs/Operators.ct`](test/Programs/Operators.ct) and
[`test/Programs/OperatorsByType.ct`](test/Programs/OperatorsByType.ct).

## Missing arguments

In an expression, `◌` stands for a missing argument and makes a function:
`(◌+ 1)` adds one, and `(p ◌)` applies `p`. The function normally covers
the nearest enclosing brackets. If a function does not fit there, it
covers the next enclosing brackets where one does. For example,
`ap (suc (suc ◌)) p` means `ap (λ x → suc (suc x)) p`, because `suc`
expects a number and not a function. Paths and `transp` work the same way:
`PathP (Vector A (e ◌)) v w` means `PathP (λ i → Vector A (e i)) v w`.

A function made by `◌` never extends beyond an enclosing `λ` or `let`, or
beyond brackets that contain a `◌` of their own.
