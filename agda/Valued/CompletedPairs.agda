module Valued.CompletedPairs (Variables : Prop) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Pairs
open import Valued.Contexts Variables
open import Valued.Regions Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.PairFamilies Variables
open import Valued.Completed Variables

-- A pair that is known in a region is completed in each part.
module Complete-pair (v : Variables) {Γ : Conᵛ} {i : Nat} (F : Familyᵛ Γ i) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Pairsᵛ F [ pRᵛ {K = K} ]ᵛᵀ)) where
  A = type-of (domᵛ F)
  B = type-of (codᵛ F)
  A⁻ = A [ pRᵛ {K = K} ]ᵛᵀ
  B⁻ = B [ pRᵛ {K = K} ↑ᵛ ]ᵛᵀ

  known-first : Tmᵛ (Γ ▷Rᵛ K) A⁻
  known-first = part₁ᵛ {A = A⁻} {B⁻} u refl refl

  first : Tmᵛ Γ A
  first = completeᵛ v (domᵛ F) K known-first refl

  first-known : first [ pRᵛ {K = K} ]ᵛ refl ≡ω known-first
  first-known = completed-inside {v = v} {domᵛ F} {K} {known-first}

  known-second : Tmᵛ (Γ ▷Rᵛ K) (B [ ⟨ first ⟩ᵛ ∘ᵛ pRᵛ {K = K} ]ᵛᵀ)
  known-second = part₂ᵛ {A = A⁻} {B⁻} u refl (congω (λ w → B⁻ [ ⟨ w ⟩ᵛ ]ᵛᵀ) first-known)

  second : Tmᵛ Γ (B [ ⟨ first ⟩ᵛ ]ᵛᵀ)
  second = completeᵛ v (codᵛ F [ ⟨ first ⟩ᵛ ]ᴷᵛ) K known-second refl

  opaque
    complete-pair : Tmᵛ Γ (Pairsᵛ F)
    complete-pair = pairᵛ {A = A} {B} first second refl

    complete-pair-syn : ⌊ complete-pair ⌋ᵗ ≡ ⌊ u ⌋ᵗ
    complete-pair-syn = pair-parts {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} {⌊ u ⌋ᵗ}

    complete-pair-reached : (f : Everywhere K) → complete-pair ≡ω u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl
    complete-pair-reached f = transω (same-pairᵛ {A = A} {B} first-part (congω (λ w → B [ ⟨ w ⟩ᵛ ]ᵛᵀ) first-part) (transω (complete-everywhere {v = v} {codᵛ F [ ⟨ first ⟩ᵛ ]ᴷᵛ} {K} {known-second} f) refl))
      (pair-partsᵛ {A = A} {B} (u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl))
      where
      first-part : first ≡ω part₁ᵛ {A = A} {B} (u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl) refl refl
      first-part = complete-everywhere {v = v} {domᵛ F} {K} {known-first} f

module _ (v : Variables) {Γ Δ : Conᵛ} {i : Nat} (F : Familyᵛ Γ i) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Pairsᵛ F [ pRᵛ {K = K} ]ᵛᵀ)) (σ : Subᵛ Δ Γ) where
  opaque
    unfolding Complete-pair.complete-pair

    complete-pair-moved : Complete-pair.complete-pair v F K u [ σ ]ᵛ refl ≡ω Complete-pair.complete-pair v (F [ σ ]ᶠ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl)
    complete-pair-moved = refl
