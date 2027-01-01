open import Fragment.Contexts

module Fragment.UniverseShapes (Ω : Con) where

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

record Raised {a : Level} (A : Set a) : Set (lsuc a) where
  constructor raised
  field inside : A
open Raised

record One {a : Level} : Set a where
  constructor one-thing

universes-model : Universes
universes-model = record
  { Uᴹ = λ i → Uᴹ i ; Elᴹ = λ tᴹ → shapes λ γ x → of tᴹ γ x
  ; codeᴹ = λ Aᴹ e → codeᴹ Aᴹ e
  ; U[]ᴹ = refl ; El[]ᴹ = λ e → refl ; code[]ᴹ = (λ where refl refl e → refl) ; Elcodeᴹ = λ e → refl ; codeElᴹ = (λ where refl e → refl)
  ; Upᴹ = Upᴹ ; raiseᴹ = λ {Aᴹ = Aᴹ} tᴹ e → raiseᴹ {Aᴹ = Aᴹ} tᴹ e ; lowerᴹ = λ {Aᴹ = Aᴹ} tᴹ e d → lowerᴹ {Aᴹ = Aᴹ} tᴹ e d
  ; Up[]ᴹ = refl ; raise[]ᴹ = (λ where refl refl e → refl) ; lower[]ᴹ = (λ where refl refl refl e d → refl) ; Upβᴹ = (λ where refl e refl d → refl) ; Upηᴹ = (λ where refl refl refl e → refl)
  }
  where
  Uᴹ : {Γᴹ : Worlds Γ} (i : Nat) → Shapes Γᴹ (suc i) (U i)
  Uᴹ i = shapes λ γ x → shape universe (λ t → Shape i (El t)) (λ t → shape other (λ _ → One) (λ _ → one-thing))
  code-written : {A : Ty Γ i} {X : Ty Γ (suc i)} (e : X ≡ U i) (γ : Sub Ω Γ) → at-type (cong (_[ γ ]T) e) (code A refl [ γ ] refl) ≡ code A e [ γ ] refl
  code-written refl γ = refl
  codeᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {X : Ty Γ (suc i)} {Xᴹ : Shapes Γᴹ (suc i) X} → Shapes Γᴹ i A → (e : Xᴹ is Uᴹ {Γᴹ = Γᴹ} i) → Value Γᴹ Xᴹ (code A (fstω e))
  codeᴹ {i = i} {A = A} Aᴹ e = value λ γ x → carried {Aᴹ = Uᴹ i} e γ x {code A refl [ γ ] refl} (code-written {A = A} (fstω e) γ) (at Aᴹ γ x)
  Upᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} → Shapes Γᴹ i A → Shapes Γᴹ (suc i) (Up A)
  Upᴹ {A = A} Aᴹ = shapes λ γ x → shape other (λ t → Raised (Values (at Aᴹ γ x) (lower {A = A [ γ ]T} t refl refl))) (λ t → raised (some (at Aᴹ γ x) _))
  raise-written : {A : Ty Γ i} {X : Ty Γ (suc i)} (t : Tm Γ A) (e : X ≡ Up A) (γ : Sub Ω Γ) → at-type (cong (_[ γ ]T) e) (raise {A = A} t refl [ γ ] refl) ≡ raise t e [ γ ] refl
  raise-written t refl γ = refl
  raiseᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {X : Ty Γ (suc i)} {Xᴹ : Shapes Γᴹ (suc i) X} {Aᴹ : Shapes Γᴹ i A} {t : Tm Γ A} → Value Γᴹ Aᴹ t → (e : Xᴹ is Upᴹ Aᴹ) → Value Γᴹ Xᴹ (raise t (fstω e))
  raiseᴹ {A = A} {Aᴹ = Aᴹ} {t} tᴹ e = value λ γ x → carried {Aᴹ = Upᴹ Aᴹ} e γ x {raise {A = A} t refl [ γ ] refl} (raise-written t (fstω e) γ) (raised (of tᴹ γ x))
  lower-written : {A D : Ty Γ i} {X : Ty Γ (suc i)} (t : Tm Γ X) (e : X ≡ Up A) (d : D ≡ A) (γ : Sub Ω Γ) →
    at-type (cong (_[ γ ]T) d) (lower {A = A [ γ ]T} (at-type (cong (_[ γ ]T) (sym e)) (t [ γ ] refl)) refl refl) ≡ lower t e d [ γ ] refl
  lower-written t refl refl γ = refl
  lowerᴹ : {Γᴹ : Worlds Γ} {A D : Ty Γ i} {X : Ty Γ (suc i)} {Xᴹ : Shapes Γᴹ (suc i) X} {Aᴹ : Shapes Γᴹ i A} {Dᴹ : Shapes Γᴹ i D} {t : Tm Γ X} →
    Value Γᴹ Xᴹ t → (e : Xᴹ is Upᴹ Aᴹ) (d : Dᴹ is Aᴹ) → Value Γᴹ Dᴹ (lower t (fstω e) (fstω d))
  lowerᴹ {Aᴹ = Aᴹ} {t = t} tᴹ e d = value λ γ x → carried {Aᴹ = Aᴹ} d γ x (lower-written t (fstω e) (fstω d) γ) (inside (carried {Bᴹ = Upᴹ Aᴹ} (symω e) γ x refl (of tᴹ γ x)))
