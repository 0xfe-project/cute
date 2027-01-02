module Valued.CompletedFunctions (Variables : Prop) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Functions
open import Valued.Contexts Variables
open import Valued.Regions Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.Completed Variables

-- A function that is known in a region is completed at every argument.
module _ (v : Variables) {Γ : Conᵛ} {i : Nat} (F : Familyᵛ Γ i) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ pRᵛ {K = K} ]ᵛᵀ)) where
  private
    A = type-of (domᵛ F)
    B = type-of (codᵛ F)
    K⁺ : Regionᵛ (Γ ▷ᵛ A)
    K⁺ = K [ pᵛ {A = A} ]ᴿ

    at-argument : Tmᵛ (Γ ▷ᵛ A ▷Rᵛ K⁺) (B [ pRᵛ {K = K⁺} ]ᵛᵀ)
    at-argument = appᵛ {A = A [ pᵛ {A = A} ∘ᵛ pRᵛ {K = K⁺} ]ᵛᵀ} {B [ (pᵛ {A = A} ∘ᵛ pRᵛ {K = K⁺}) ↑ᵛ ]ᵛᵀ} (u [ _↑Rᵛ {K = K} (pᵛ {A = A}) ]ᵛ refl) refl (qᵛ refl [ pRᵛ {K = K⁺} ]ᵛ refl) refl

  opaque
    complete-function : Tmᵛ Γ (Πᵛ A B)
    complete-function = lamᵛ {A = A} {B} (completeᵛ v (codᵛ F) K⁺ at-argument refl) refl

    complete-function-syn : ⌊ complete-function ⌋ᵗ ≡ ⌊ u ⌋ᵗ
    complete-function-syn = Πη {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} {⌊ u ⌋ᵗ}

    complete-function-reached : (f : Everywhere K) → complete-function ≡ω u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl
    complete-function-reached f = transω (congω (λ w → lamᵛ {A = A} {B} w refl) (complete-everywhere {v = v} {codᵛ F} {K⁺} {at-argument} (everywhere-at {K = K} f (pᵛ {A = A}))))
      (Πηᵛ {A = A} {B} {u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl})

module _ (v : Variables) {Γ Δ : Conᵛ} {i : Nat} (F : Familyᵛ Γ i) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ pRᵛ {K = K} ]ᵛᵀ)) (σ : Subᵛ Δ Γ) where
  opaque
    unfolding complete-function

    complete-function-moved : complete-function v F K u [ σ ]ᵛ refl ≡ω complete-function v (F [ σ ]ᶠ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl)
    complete-function-moved = refl
