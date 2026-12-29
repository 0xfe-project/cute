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

```cute
record Pair-of-monoids ℓ : Type (ℓ + 1) where
  include Monoid ℓ as first
  include Monoid ℓ with [ .Element => Element ]
    renaming [ .◌·◌ => ◌*◌ , .unit => ones , .unit-left => one-left ]
    as second
  same-unit : unit ≡ ones

record Named ℓ : Type (ℓ + 1) where
  include Pair-of-monoids ℓ as pair
  chosen : Element

squared (N : Named ℓ) : N .Element
squared => N .◌*◌ (N .unit) (N .◌·◌ (N .ones) (N .chosen))

first-of (N : Named ℓ) : Monoid ℓ
first-of => N .pair .first

unit-within (N : Named ℓ) : N .Element
unit-within => Named.unit N
```
