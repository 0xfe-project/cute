module Cubes.Impossible (Variables : Prop) where

open import Equality
open import Cubes.Decisions Variables using (⊥ᵖ)

nothing-from : ∀ {ℓ} {A : Set ℓ} → ⊥ᵖ → A
nothing-from ()

nothing-equal : ∀ {ℓ} {A : Set ℓ} {x y : A} → ⊥ᵖ → x ≡ y
nothing-equal ()

-- Functions on proofs are equal if their values are.
data Proof (P : Prop) : Set where
  proof : P → Proof P

on-proofs : ∀ {ℓ} {P : Prop} {B : P → Set ℓ} {x y : ∀ p → B p} → (∀ p → x p ≡ y p) → x ≡ y
on-proofs {P = P} {B} {x} {y} e = cong (λ h p → h (proof p)) {applied x} {applied y} (pointwise λ { (proof p) → e p })
  where
  known : Proof P → P
  known (proof p) = p
  applied : (∀ p → B p) → (b : Proof P) → B (known b)
  applied x (proof p) = x p

no-proof : ∀ {ℓ} {P : Prop ℓ} → ⊥ᵖ → P
no-proof ()
