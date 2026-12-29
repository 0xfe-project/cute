# Records

`add .unit` is a field of `add`.

```cute
open import Cute.Path
open import Cute.Data.Nat

record Monoid ℓ : Type (ℓ + 1) where
  Element : Type ℓ
  ◌·◌ : Element → Element → Element
  unit : Element
  unit-left : (x : Element) → unit · x ≡ x

add : Monoid 0
add <= split
  .Element => ℕ
  .◌·◌ => ℕ.◌+◌
  .unit => 0
  .unit-left n => refl

unit-of (M : Monoid ℓ) : M .Element
unit-of => M .unit

record Group ℓ : Type (ℓ + 1) where
  include Monoid ℓ renaming [ .unit => one ] as monoid
  inverse : Element → Element

one-of (G : Group ℓ) : (G .monoid) .Element
one-of => G .one
```
