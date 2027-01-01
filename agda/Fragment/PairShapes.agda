open import Fragment.Contexts

module Fragment.PairShapes (Ω : Con) where

open import Equality
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Places
open import Fragment.Universes
open import Terms.Larger
open import Fragment.Model.Sorts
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

private variable
  k : Nat

-- What depends only on a part of a thing is carried along the equality of the parts.
only-parts : {ℓ m n : Level} {X : Set ℓ} {Y : Set m} (g : X → Y) (G : Y → Set n) {s t : X} (e : s ≡ t) (u : G (g s)) → carry₀ (λ k _ → G (g k)) u e ≡ carry₀ (λ y _ → G y) u (cong g e)
only-parts g G refl u = refl

both-parts : {A : Ty Ω i} {B : Ty (Ω ▷ A) j} {s : k ≡ larger i j} → Tm Ω (Σ A B s) → Two (Tm Ω A) λ a → Tm Ω (B [ ⟨ a ⟩ ]T)
both-parts {s = s} p = two (part₁ {s = s} p refl refl) (part₂ {s = s} p refl refl)

Σ-of : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} (Aᴹ : Shapes Γᴹ i A) → Shapes (Γᴹ ▷ᴹ Aᴹ) j B → (s : k ≡ larger i j) → Same k (larger i j) → Shapes Γᴹ k (Σ A B s)
Σ-of {A = A} {B} Aᴹ Bᴹ s same = shapes λ γ x → shape (pairs (A [ γ ]T) (B [ γ ↑ ]T))
  (λ p → Two (Values (at Aᴹ γ x) (part₁ {s = s} p refl refl)) λ v → Values (at Bᴹ (γ , part₁ {s = s} p refl refl [ refl ]) (extended x v)) (part₂ {s = s} p refl refl))
  (λ p → two (some (at Aᴹ γ x) _) (some (at Bᴹ (γ , part₁ {s = s} p refl refl [ refl ]) (extended x _)) _))

Σᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} (Aᴹ : Shapes Γᴹ i A) → Shapes (Γᴹ ▷ᴹ Aᴹ) j B → (s : k ≡ larger i j) → Shapes Γᴹ k (Σ A B s)
Σᴹ Aᴹ Bᴹ s = Σ-of Aᴹ Bᴹ s (known s)

pair-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} (e : C ≡ Σ A B s) (γ : Sub Ω Γ) →
  at-type (cong (_[ γ ]T) e) (pair {A = A} {B} {s} t u refl [ γ ] refl) ≡ pair {s = s} t u e [ γ ] refl
pair-written refl γ = refl

pairᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {Cᴹ : Shapes Γᴹ k C} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) j B}
  (tᴹ : Value Γᴹ Aᴹ t) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) → Value Γᴹ (Bᴹ [ one tᴹ a ]Tᴹ) u → (m : Same k (larger i j)) (e : Cᴹ is Σ-of Aᴹ Bᴹ s m) → Value Γᴹ Cᴹ (pair {s = s} t u (fstω e))
pairᴹ {A = A} {B} {s} {t = t} {u} {Aᴹ = Aᴹ} {Bᴹ} tᴹ a uᴹ same e = value λ γ x → carried {Aᴹ = Σ-of Aᴹ Bᴹ s same} e γ x {pair {A = A} {B} {s} t u refl [ γ ] refl} (pair-written {s = s} {t = t} {u} (fstω e) γ) (two (of tᴹ γ x) (of uᴹ γ x))

first-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ i} {t : Tm Γ C} (e : C ≡ Σ A B s) (d : D ≡ A) (γ : Sub Ω Γ) →
  at-type (cong (_[ γ ]T) d) (part₁ {A = A [ γ ]T} {B [ γ ↑ ]T} {s} (at-type (cong (_[ γ ]T) (sym e)) (t [ γ ] refl)) refl refl) ≡ part₁ {s = s} t e d [ γ ] refl
first-written refl refl γ = refl

part₁ᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Shapes Γᴹ k C} {Dᴹ : Shapes Γᴹ i D} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) j B} →
  Value Γᴹ Cᴹ t → (m : Same k (larger i j)) (e : Cᴹ is Σ-of Aᴹ Bᴹ s m) (d : Dᴹ is Aᴹ) → Value Γᴹ Dᴹ (part₁ {s = s} t (fstω e) (fstω d))
part₁ᴹ {s = s} {t = t} {Aᴹ = Aᴹ} {Bᴹ} tᴹ same e d = value λ γ x → carried {Aᴹ = Aᴹ} d γ x (first-written {s = s} {t = t} (fstω e) (fstω d) γ) (one-of (carried {Bᴹ = Σ-of Aᴹ Bᴹ s same} (symω e) γ x refl (of tᴹ γ x)))

-- A pair in the other writing of its type
rewritten : {Γᴹ : Worlds Γ} {C E : Ty Γ i} {Cᴹ : Shapes Γᴹ i C} {Eᴹ : Shapes Γᴹ i E} {t : Tm Γ C} → Value Γᴹ Cᴹ t → (e : Cᴹ is Eᴹ) → Value Γᴹ Eᴹ (t [ id ] sym (fstω e))
rewritten tᴹ e = tᴹ [ idᴹ ]ᴹ symω e

second-type : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ C} {Cᴹ : Shapes Γᴹ k C} {Dᴹ : Shapes Γᴹ j D} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) j B}
  (tᴹ : Value Γᴹ Cᴹ t) (m : Same k (larger i j)) (e : Cᴹ is Σ-of Aᴹ Bᴹ s m) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) → Dᴹ is Bᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ m e refl) a ]Tᴹ →
  Dᴹ is Bᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} (rewritten {Eᴹ = Σ-of Aᴹ Bᴹ s m} tᴹ e) m refl refl) refl ]Tᴹ
second-type tᴹ same refl a d = d

second-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ C} (e : C ≡ Σ A B s) (d : D ≡ B [ ⟨ part₁ {s = s} t e refl ⟩ ]T) (d' : D ≡ B [ ⟨ part₁ {A = A} {B} {s} (t [ id ] sym e) refl refl ⟩ ]T)
  (γ : Sub Ω Γ) → at-type (cong (_[ γ ]T) d') (part₂ {A = A} {B} {s} (t [ id ] sym e) refl refl [ γ ] refl) ≡ part₂ {s = s} t e d [ γ ] refl
second-written refl refl d' γ = refl

part₂ᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ C} {Cᴹ : Shapes Γᴹ k C} {Dᴹ : Shapes Γᴹ j D} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) j B}
  (tᴹ : Value Γᴹ Cᴹ t) (m : Same k (larger i j)) (e : Cᴹ is Σ-of Aᴹ Bᴹ s m) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Bᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ m e refl) a ]Tᴹ) → Value Γᴹ Dᴹ (part₂ {s = s} t (fstω e) (fstω d))
part₂ᴹ {s = s} {t = t} {Aᴹ = Aᴹ} {Bᴹ} tᴹ same e a d = value λ γ x →
  carried {Aᴹ = Bᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} (rewritten {Eᴹ = Σ-of Aᴹ Bᴹ s same} tᴹ e) same refl refl) refl ]Tᴹ} (second-type {Aᴹ = Aᴹ} {Bᴹ} tᴹ same e a d) γ x
    (second-written {s = s} {t = t} (fstω e) (fstω d) (fstω (second-type {Aᴹ = Aᴹ} {Bᴹ} tᴹ same e a d)) γ)
    (other-of (of (rewritten {Eᴹ = Σ-of Aᴹ Bᴹ s same} tᴹ e) γ x))

joined-again : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} (Aᴹ : Shapes Γᴹ i A) (Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) j B) {t : Tm Γ (Σ A B refl)} (tᴹ : Value Γᴹ (Σᴹ Aᴹ Bᴹ refl) t) →
  _≡ω_ {A = Σω (Tm Γ (Σ A B refl)) (Value Γᴹ (Σᴹ Aᴹ Bᴹ refl))} (pair {s = refl} (part₁ t refl refl) (part₂ t refl refl) refl , value λ γ x → two (one-of (of tᴹ γ x)) (other-of (of tᴹ γ x))) (t , tᴹ)
joined-again {A = A} {B} Aᴹ Bᴹ {t} tᴹ = again (value λ γ x → two (one-of (of tᴹ γ x)) (other-of (of tᴹ γ x))) tᴹ (pair-parts {A = A} {B} {refl} {t})
  λ γ x → only-parts (both-parts {s = refl}) (λ y → Two (Values (at Aᴹ γ x) (one-of y)) λ v → Values (at Bᴹ (γ , one-of y [ refl ]) (extended x v)) (other-of y))
    (cong (λ u → u [ γ ] refl) (pair-parts {A = A} {B} {refl} {t})) (of tᴹ γ x)

pairs-model : Pairs
pairs-model = record
  { Σᴹ = Σᴹ ; pairᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} {s} tᴹ a uᴹ e → pairᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ a uᴹ (known s) e
  ; part₁ᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} {s} tᴹ e d → part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ (known s) e d ; part₂ᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} {s} tᴹ e a d → part₂ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ (known s) e a d
  ; Σ[]ᴹ = (λ where {s = refl} l → refl) ; pair[]ᴹ = (λ where {s = refl} l a refl refl b g e → refl)
  ; part₁[]ᴹ = (λ where {s = refl} l refl refl refl f d → refl) ; part₂[]ᴹ = (λ where {s = refl} l refl a refl refl f b d → refl)
  ; part₁-pairᴹ = (λ where {s = refl} a refl e refl d → refl) ; part₂-pairᴹ = (λ where {s = refl} a a' refl e refl d → refl)
  ; pair-partsᴹ = λ where {Aᴹ = Aᴹ} {Bᴹ} {refl} {tᴹ = tᴹ} a → joined-again Aᴹ Bᴹ tᴹ
  }
