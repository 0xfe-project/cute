open import Fragment.Contexts

module Fragment.PairShapes (Ω : Con) where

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
open import Fragment.SameValues Ω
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


open Two

-- What depends only on a part of a thing is carried along the equality of the parts.
only-parts : {ℓ m n : Level} {X : Set ℓ} {Y : Set m} (g : X → Y) (G : Y → Set n) {s t : X} (e : s ≡ t) (u : G (g s)) → carry₀ (λ k _ → G (g k)) u e ≡ carry₀ (λ y _ → G y) u (cong g e)
only-parts g G refl u = refl

both-parts : {A : Ty Ω i} {B : Ty (Ω ▷ A) i} → Tm Ω (Σ A B) → Two (Tm Ω A) λ a → Tm Ω (B [ ⟨ a ⟩ ]T)
both-parts p = two (part₁ p refl refl) (part₂ p refl refl)

Σᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴹ : Shapes Γᴹ i A) → Shapes (Γᴹ ▷ᴹ Aᴹ) i B → Shapes Γᴹ i (Σ A B)
Σᴹ {A = A} {B} Aᴹ Bᴹ = shapes λ γ x → shape (pairs (A [ γ ]T) (B [ γ ↑ ]T))
  (λ p → Two (Values (at Aᴹ γ x) (part₁ p refl refl)) λ v → Values (at Bᴹ (γ , part₁ p refl refl [ refl ]) (extended x v)) (part₂ p refl refl))
  (λ p → two (some (at Aᴹ γ x) _) (some (at Bᴹ (γ , part₁ p refl refl [ refl ]) (extended x _)) _))

pair-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C : Ty Γ i} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} (e : C ≡ Σ A B) (γ : Sub Ω Γ) →
  at-type (cong (_[ γ ]T) e) (pair {A = A} {B} t u refl [ γ ] refl) ≡ pair t u e [ γ ] refl
pair-written refl γ = refl

pairᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C : Ty Γ i} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {Cᴹ : Shapes Γᴹ i C} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) i B}
  (tᴹ : Value Γᴹ Aᴹ t) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) → Value Γᴹ (Bᴹ [ one tᴹ a ]Tᴹ) u → (e : Cᴹ is Σᴹ Aᴹ Bᴹ) → Value Γᴹ Cᴹ (pair t u (fstω e))
pairᴹ {A = A} {B} {t = t} {u} {Aᴹ = Aᴹ} {Bᴹ} tᴹ a uᴹ e = value λ γ x → carried {Aᴹ = Σᴹ Aᴹ Bᴹ} e γ x {pair {A = A} {B} t u refl [ γ ] refl} (pair-written {t = t} {u} (fstω e) γ) (two (of tᴹ γ x) (of uᴹ γ x))

first-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} (e : C ≡ Σ A B) (d : D ≡ A) (γ : Sub Ω Γ) →
  at-type (cong (_[ γ ]T) d) (part₁ {A = A [ γ ]T} {B [ γ ↑ ]T} (at-type (cong (_[ γ ]T) (sym e)) (t [ γ ] refl)) refl refl) ≡ part₁ t e d [ γ ] refl
first-written refl refl γ = refl

part₁ᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Shapes Γᴹ i C} {Dᴹ : Shapes Γᴹ i D} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) i B} →
  Value Γᴹ Cᴹ t → (e : Cᴹ is Σᴹ Aᴹ Bᴹ) (d : Dᴹ is Aᴹ) → Value Γᴹ Dᴹ (part₁ t (fstω e) (fstω d))
part₁ᴹ {t = t} {Aᴹ = Aᴹ} {Bᴹ} tᴹ e d = value λ γ x → carried {Aᴹ = Aᴹ} d γ x (first-written {t = t} (fstω e) (fstω d) γ) (one-of (carried {Bᴹ = Σᴹ Aᴹ Bᴹ} (symω e) γ x refl (of tᴹ γ x)))

-- A pair in the other writing of its type
rewritten : {Γᴹ : Worlds Γ} {C E : Ty Γ i} {Cᴹ : Shapes Γᴹ i C} {Eᴹ : Shapes Γᴹ i E} {t : Tm Γ C} → Value Γᴹ Cᴹ t → (e : Cᴹ is Eᴹ) → Value Γᴹ Eᴹ (t [ id ] sym (fstω e))
rewritten tᴹ e = tᴹ [ idᴹ ]ᴹ symω e

second-type : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Shapes Γᴹ i C} {Dᴹ : Shapes Γᴹ i D} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) i B}
  (tᴹ : Value Γᴹ Cᴹ t) (e : Cᴹ is Σᴹ Aᴹ Bᴹ) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) → Dᴹ is Bᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e refl) a ]Tᴹ →
  Dᴹ is Bᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} (rewritten {Eᴹ = Σᴹ Aᴹ Bᴹ} tᴹ e) refl refl) refl ]Tᴹ
second-type tᴹ refl a d = d

second-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} (e : C ≡ Σ A B) (d : D ≡ B [ ⟨ part₁ t e refl ⟩ ]T) (d' : D ≡ B [ ⟨ part₁ {A = A} {B} (t [ id ] sym e) refl refl ⟩ ]T)
  (γ : Sub Ω Γ) → at-type (cong (_[ γ ]T) d') (part₂ {A = A} {B} (t [ id ] sym e) refl refl [ γ ] refl) ≡ part₂ t e d [ γ ] refl
second-written refl refl d' γ = refl

part₂ᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Shapes Γᴹ i C} {Dᴹ : Shapes Γᴹ i D} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) i B}
  (tᴹ : Value Γᴹ Cᴹ t) (e : Cᴹ is Σᴹ Aᴹ Bᴹ) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Bᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e refl) a ]Tᴹ) → Value Γᴹ Dᴹ (part₂ t (fstω e) (fstω d))
part₂ᴹ {t = t} {Aᴹ = Aᴹ} {Bᴹ} tᴹ e a d = value λ γ x →
  carried {Aᴹ = Bᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} (rewritten {Eᴹ = Σᴹ Aᴹ Bᴹ} tᴹ e) refl refl) refl ]Tᴹ} (second-type {Aᴹ = Aᴹ} {Bᴹ} tᴹ e a d) γ x
    (second-written {t = t} (fstω e) (fstω d) (fstω (second-type {Aᴹ = Aᴹ} {Bᴹ} tᴹ e a d)) γ)
    (other-of (of (rewritten {Eᴹ = Σᴹ Aᴹ Bᴹ} tᴹ e) γ x))

joined-again : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴹ : Shapes Γᴹ i A) (Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) i B) {t : Tm Γ (Σ A B)} (tᴹ : Value Γᴹ (Σᴹ Aᴹ Bᴹ) t) →
  _≡ω_ {A = Σω (Tm Γ (Σ A B)) (Value Γᴹ (Σᴹ Aᴹ Bᴹ))} (pair (part₁ t refl refl) (part₂ t refl refl) refl , value λ γ x → two (one-of (of tᴹ γ x)) (other-of (of tᴹ γ x))) (t , tᴹ)
joined-again {A = A} {B} Aᴹ Bᴹ {t} tᴹ = again (value λ γ x → two (one-of (of tᴹ γ x)) (other-of (of tᴹ γ x))) tᴹ (pair-parts {A = A} {B} {t})
  λ γ x → only-parts both-parts (λ y → Two (Values (at Aᴹ γ x) (one-of y)) λ v → Values (at Bᴹ (γ , one-of y [ refl ]) (extended x v)) (other-of y))
    (cong (λ u → u [ γ ] refl) (pair-parts {A = A} {B} {t})) (of tᴹ γ x)

pairs-model : Pairs
pairs-model = record
  { Σᴹ = Σᴹ ; pairᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} tᴹ a uᴹ e → pairᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ a uᴹ e
  ; part₁ᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e d → part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e d ; part₂ᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e a d → part₂ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e a d
  ; Σ[]ᴹ = λ l → refl ; pair[]ᴹ = (λ where l a refl refl b g e → refl)
  ; part₁[]ᴹ = (λ where l refl refl refl f d → refl) ; part₂[]ᴹ = (λ where l refl a refl refl f b d → refl)
  ; part₁-pairᴹ = (λ where a refl e refl d → refl) ; part₂-pairᴹ = (λ where a a' refl e refl d → refl)
  ; pair-partsᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} {tᴹ} a → joined-again Aᴹ Bᴹ tᴹ
  }
