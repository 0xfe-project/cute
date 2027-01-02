module Valued.JoinLaws (Variables : Prop) where

open import Equality
open import Syntax.Contexts 
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
import Terms.JoinedFunctions
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Families Variables

open import Valued.JoinedFunctions Variables

module _ {Γ Δ : Conᵛ} (F : Familyᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F))))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where

  syn-joined : ⌊ Join-functionᵛ.joined-functions F {r} {s} c u a b ⌋ᵗ ≡ Terms.JoinedFunctions.Compose-function.joined-functions (plain-family F) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)
  syn-joined = refl

  joined-moved : (σ : Subᵛ Δ Γ) → Join-functionᵛ.joined-functions F {r} {s} c u a b [ σ ]ᵛ refl ≡ω
    Join-functionᵛ.joined-functions (F [ σ ]ᶠ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
  joined-moved σ = refl
