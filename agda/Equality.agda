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
  carry₀ : ∀ {ℓ m} {A : Set m} {x : A} (P : (y : A) → x ≡ y → Set ℓ) → P x refl → {y : A} (e : x ≡ y) → P y e
  carry₀-refl : ∀ {ℓ m} {A : Set m} {x : A} (P : (y : A) → x ≡ y → Set ℓ) (u : P x refl) (e : x ≡ x) → carry₀ P u e ≡ u
{-# REWRITE carry-refl carry₀-refl #-}

-- Functions with equal values are equal, whatever the sizes are.
postulate
  pointwise   : ∀ {ℓ m} {A : Set ℓ} {B : A → Set m} {f g : ∀ a → B a} → (∀ a → f a ≡ g a) → f ≡ g
  pointwise-ω : ∀ {ℓ} {A : Set ℓ} {B : A → Setω} {f g : ∀ a → B a} → (∀ a → f a ≡ω g a) → f ≡ω g
  pointwiseω  : ∀ {ℓ} {A : Setω} {B : A → Set ℓ} {f g : ∀ a → B a} → (∀ a → f a ≡ g a) → f ≡ω g
  pointwiseωω : {A : Setω} {B : A → Setω} {f g : ∀ a → B a} → (∀ a → f a ≡ω g a) → f ≡ω g

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl e = e

cong : ∀ {ℓ m} {A : Set ℓ} {B : Set m} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

symω : {A : Setω} {x y : A} → x ≡ω y → y ≡ω x
symω refl = refl

transω : {A : Setω} {x y z : A} → x ≡ω y → y ≡ω z → x ≡ω z
transω refl e = e

congω₀ : ∀ {ℓ} {A : Set ℓ} {B : Setω} (f : A → B) {x y : A} → x ≡ y → f x ≡ω f y
congω₀ f refl = refl

congω : {A B : Setω} (f : A → B) {x y : A} → x ≡ω y → f x ≡ω f y
congω f refl = refl
