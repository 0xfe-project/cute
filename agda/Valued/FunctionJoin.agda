module Valued.FunctionJoin (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
open import Syntax.FunctionCompositions
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Families Variables
open import Valued.JoinedFunctions Variables
open import Valued.JoinLaws Variables

-- Composing functions, known only by its laws
module _ {Γ : Conᵛ} (F : Familyᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F))))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  opaque
    joinᶠ : Tmᵛ Γ (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)))
    joinᶠ = Join-functionᵛ.joined-functions F {r} {s} c u a b

    join-syn : (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) →
      ⌊ joinᶠ ⌋ᵗ ≡ comp {X = Π ⌊ type-of (domᵛ F) ⌋ᵀ ⌊ type-of (codᵛ F) ⌋ᵀ} {A = Π ⌊ type-of (domᵛ F) ⌋ᵀ ⌊ type-of (codᵛ F) ⌋ᵀ} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
    join-syn b' = sym (comp-Π (plain-family F) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b')

    join-reachedᶠ : (f : r ≡ finish) → joinᶠ ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
    join-reachedᶠ f = Join-functionᵛ.joined-reached F {r} {s} c u a b f

module _ {Γ Δ : Conᵛ} (F : Familyᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F))))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  opaque
    unfolding joinᶠ

    join-movedᶠ : (σ : Subᵛ Δ Γ) → ∀ b' → joinᶠ F {r} {s} c u a b [ σ ]ᵛ refl ≡ω joinᶠ (F [ σ ]ᶠ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) b'
    join-movedᶠ σ b' = joined-moved F {r} {s} c u a b σ
