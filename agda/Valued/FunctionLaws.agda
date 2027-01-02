import Cubes.Decisions

module Valued.FunctionLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
import Terms.CarriedFunctions
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.CarriedFunctions Variables decisions

carried-moved : {Γ Δ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (σ : Subᵛ Δ Γ) →
  Carry-functionᵛ.carried F r c t [ σ ]ᵛ refl ≡ω Carry-functionᵛ.carried (F [ σ ↑Iᵛ ]ᶠ) (r [ ⌊ σ ⌋ˢ ]I) (moved-family {F = F} {r} c σ) (t [ σ ]ᵛ refl)
carried-moved F r c t σ = refl

-- Along a line that does not change, with every place reached, a function is carried to itself.
module _ {Γ : Conᵛ} (K : Familyᵛ Γ i) (c : Unchangingᶠ (K [ pIᵛ ]ᶠ) finish) (t : Tmᵛ Γ (Πᵛ (type-of (domᵛ K)) (type-of (codᵛ K)))) where
  open Carry-functionᵛ (K [ pIᵛ ]ᶠ) finish c using (back-stays; line-finish; result-line; result-unchanging; from; carried)

  at-argument : {C : Tyᵛ (Γ ▷ᵛ type-of (domᵛ K)) i} (v : Tmᵛ (Γ ▷ᵛ type-of (domᵛ K)) (type-of (domᵛ K) [ pᵛ ]ᵛᵀ)) →
    C ≡ω type-of (codᵛ K) [ _,_[_]ᵛ {A = type-of (domᵛ K)} pᵛ v refl ]ᵛᵀ → Tmᵛ (Γ ▷ᵛ type-of (domᵛ K)) C
  at-argument v e = appᵛ {A = type-of (domᵛ K) [ pᵛ ]ᵛᵀ} {type-of (codᵛ K) [ pᵛ ↑ᵛ ]ᵛᵀ} (t [ pᵛ ]ᵛ refl) refl v e

  same-argument : {C : Tyᵛ (Γ ▷ᵛ type-of (domᵛ K)) i} {v w : Tmᵛ (Γ ▷ᵛ type-of (domᵛ K)) (type-of (domᵛ K) [ pᵛ ]ᵛᵀ)} → v ≡ω w → ∀ e e' → at-argument {C} v e ≡ω at-argument {C} w e'
  same-argument refl e e' = refl

  results-are : transpᵛ result-line finish result-unchanging (from t) (congω (type-of (codᵛ K [ pIᵛ ↑ᵛ ]ᴷᵛ) [_]ᵛᵀ) (symω line-finish)) ≡ω at-argument (qᵛ refl) refl
  results-are = transω (transp-reachedᵛ {A = result-line} refl) (same-argument (back-stays ⟨ start ⟩Iᵛ refl refl) _ refl)

  carried-constant : carried t ≡ω t
  carried-constant = transω (congω (λ v → lamᵛ {A = type-of (domᵛ K)} {type-of (codᵛ K)} v refl) results-are) (Πηᵛ {A = type-of (domᵛ K)} {type-of (codᵛ K)} {t})
