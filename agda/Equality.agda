module Equality where

open import Agda.Primitive public

infix 4 _≡_ _≡ω_ _≡ω₁_

data _≡_ {ℓ} {A : Set ℓ} (x : A) : A → Prop where
  refl : x ≡ x

data _≡ω_ {A : Setω} (x : A) : A → Prop where
  refl : x ≡ω x

data _≡ω₁_ {A : Setω₁} (x : A) : A → Prop where
  refl : x ≡ω₁ x

{-# BUILTIN REWRITE _≡_ #-}
{-# BUILTIN REWRITE _≡ω_ #-}
{-# BUILTIN REWRITE _≡ω₁_ #-}

-- Equalities are propositions, and still values can be carried along them.
-- Along an equality between things that are already the same, nothing happens.
postulate
  carry : ∀ {ℓ} {A : Setω} {x : A} (P : (y : A) → x ≡ω y → Set ℓ) → P x refl → {y : A} (e : x ≡ω y) → P y e
  carry-refl : ∀ {ℓ} {A : Setω} {x : A} (P : (y : A) → x ≡ω y → Set ℓ) (u : P x refl) (e : x ≡ω x) → carry P u e ≡ u
{-# REWRITE carry-refl #-}

-- Functions with equal values are equal.
postulate
  pointwise : ∀ {ℓ} {A : Set} {B : A → Setω} {C : ∀ a → B a → Set ℓ} {f g : ∀ a b → C a b} → (∀ a b → f a b ≡ g a b) → f ≡ω g
  pointwise₀ : ∀ {ℓ m} {A : Set ℓ} {B : A → Set m} {f g : ∀ a → B a} → (∀ a → f a ≡ g a) → f ≡ g

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl e = e

cong : ∀ {ℓ m} {A : Set ℓ} {B : Set m} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

symω : {A : Setω} {x y : A} → x ≡ω y → y ≡ω x
symω refl = refl
