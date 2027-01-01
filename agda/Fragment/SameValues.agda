open import Fragment.Contexts

module Fragment.SameValues (Ω : Con) where

open import Equality
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Places
open import Fragment.Universes
open import Fragment.Model.Sorts
open import Fragment.Induction
import Fragment.Model.Substitutions
import Fragment.Model.Contexts
import Fragment.Model.Places
import Fragment.Model.Lifting
import Fragment.Model.Functions
import Fragment.Model.Pairs
import Fragment.Model.Paths
import Fragment.Model.Universes

open import Fragment.Shapes Ω
open Sorts sorts
open Fragment.Model.Substitutions sorts using (_is_)
open Fragment.Model.Substitutions.Substitutions substitutions
open Fragment.Model.Contexts.Contexts contexts
open Fragment.Model.Places.Places places
open Fragment.Model.Lifting sorts substitutions contexts
open Fragment.Model.Functions sorts substitutions contexts
open Fragment.Model.Pairs sorts substitutions contexts
open Fragment.Model.Paths sorts substitutions contexts
open Fragment.Model.Universes sorts substitutions contexts
open Worlds
open Shape
open Change
open Shapes
open Value
open Ends
open Extended
open Placed

-- Two values are the same if their terms are, and their values are after the one is carried to the other.
again : {Γᴹ : Worlds Γ} {A : Ty Γ i} {Aᴹ : Shapes Γᴹ i A} {s t : Tm Γ A} (sᴹ : Value Γᴹ Aᴹ s) (tᴹ : Value Γᴹ Aᴹ t) (e : s ≡ t) →
  (∀ γ x → carry₀ (λ u _ → Values (at Aᴹ γ x) u) (of sᴹ γ x) (cong (λ u → u [ γ ] refl) e) ≡ of tᴹ γ x) → _≡ω_ {A = Σω (Tm Γ A) (Value Γᴹ Aᴹ)} (s , sᴹ) (t , tᴹ)
again {s = s} sᴹ tᴹ refl h = congω (λ f → (s , value f)) (pointwise-ω λ γ → pointwiseω (h γ))

by-value : {Γᴹ : Worlds Γ} {A : Ty Γ i} {Aᴹ : Shapes Γᴹ i A} {t : Tm Γ A} {sᴹ tᴹ : Value Γᴹ Aᴹ t} → (∀ γ x → of sᴹ γ x ≡ of tᴹ γ x) → sᴹ ≡ω tᴹ
by-value h = congω value (pointwise-ω λ γ → pointwiseω (h γ))

