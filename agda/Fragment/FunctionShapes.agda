open import Fragment.Contexts

module Fragment.FunctionShapes (Ω : Con) where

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

-- Applying the same function to the same element gives the same value.
equal-functions : {A : Ty Ω i} {B : Ty (Ω ▷ A) i} {V : Tm Ω A → Set (lev i)} {W : (a : Tm Ω A) → V a → Tm Ω (B [ ⟨ a ⟩ ]T) → Set (lev i)} {f g : Tm Ω (Π A B)}
  (e : f ≡ g) (u : ∀ a v → W a v (app f refl a refl)) → carry₀ (λ h _ → ∀ a v → W a v (app h refl a refl)) u e ≡ λ a v → carry₀ (λ b _ → W a v b) (u a v) (cong (λ h → app h refl a refl) e)
equal-functions refl u = refl

Πᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴹ : Shapes Γᴹ i A) → Shapes (Γᴹ ▷ᴹ Aᴹ) i B → Shapes Γᴹ i (Π A B)
Πᴹ {A = A} {B} Aᴹ Bᴹ = shapes λ γ x → shape (functions (A [ γ ]T) (B [ γ ↑ ]T))
  (λ f → (a : Tm Ω (A [ γ ]T)) (v : Values (at Aᴹ γ x) a) → Values (at Bᴹ (γ , a [ refl ]) (extended x v)) (app f refl a refl))
  (λ f a v → some (at Bᴹ (γ , a [ refl ]) (extended x v)) (app f refl a refl))

lam-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C : Ty Γ i} {t : Tm (Γ ▷ A) B} (e : C ≡ Π A B) (γ : Sub Ω Γ) → at-type (cong (_[ γ ]T) e) (lam {A = A} {B} t refl [ γ ] refl) ≡ lam t e [ γ ] refl
lam-written refl γ = refl

lamᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C : Ty Γ i} {Cᴹ : Shapes Γᴹ i C} {t : Tm (Γ ▷ A) B} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) i B} →
  Value (Γᴹ ▷ᴹ Aᴹ) Bᴹ t → (e : Cᴹ is Πᴹ Aᴹ Bᴹ) → Value Γᴹ Cᴹ (lam t (fstω e))
lamᴹ {A = A} {B} {t = t} {Aᴹ} {Bᴹ} tᴹ e = value λ γ x → carried {Aᴹ = Πᴹ Aᴹ Bᴹ} e γ x {lam {A = A} {B} t refl [ γ ] refl} (lam-written {t = t} (fstω e) γ) λ a v → of tᴹ (γ , a [ refl ]) (extended x v)

app-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} (e : C ≡ Π A B) (u : Tm Γ A) (d : D ≡ B [ ⟨ u ⟩ ]T) (γ : Sub Ω Γ) →
  at-type (cong (_[ γ ]T) d) (app {A = A [ γ ]T} {B [ γ ↑ ]T} (at-type (cong (_[ γ ]T) (sym e)) (t [ γ ] refl)) refl (u [ γ ] refl) refl) ≡ app t e u d [ γ ] refl
app-written refl u refl γ = refl

appᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {Cᴹ : Shapes Γᴹ i C} {Dᴹ : Shapes Γᴹ i D} {t : Tm Γ C} {u : Tm Γ A} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) i B} →
  Value Γᴹ Cᴹ t → (e : Cᴹ is Πᴹ Aᴹ Bᴹ) (uᴹ : Value Γᴹ Aᴹ u) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Bᴹ [ one uᴹ a ]Tᴹ) → Value Γᴹ Dᴹ (app t (fstω e) u (fstω d))
appᴹ {t = t} {u} {Aᴹ} {Bᴹ} tᴹ e uᴹ a d = value λ γ x → carried {Aᴹ = Bᴹ [ one uᴹ a ]Tᴹ} d γ x (app-written {t = t} (fstω e) u (fstω d) γ)
  (carried {Bᴹ = Πᴹ Aᴹ Bᴹ} (symω e) γ x refl (of tᴹ γ x) (u [ γ ] refl) (of uᴹ γ x))

opened-again : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴹ : Shapes Γᴹ i A) (Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) i B) {t : Tm Γ (Π A B)} (tᴹ : Value Γᴹ (Πᴹ Aᴹ Bᴹ) t) →
  _≡ω_ {A = Σω (Tm Γ (Π A B)) (Value Γᴹ (Πᴹ Aᴹ Bᴹ))}
    (_ , value λ γ x a v → of tᴹ γ x a v) (t , tᴹ)
opened-again {Γᴹ = Γᴹ} {A} {B} Aᴹ Bᴹ {t} tᴹ = again (value λ γ x a v → of tᴹ γ x a v) tᴹ (Πη {A = A} {B} {t})
  λ γ x → equal-functions {W = λ a v → Values (at Bᴹ (γ , a [ refl ]) (extended x v))} (cong (λ u → u [ γ ] refl) (Πη {A = A} {B} {t})) (of tᴹ γ x)

functions-model : Functions
functions-model = record
  { Πᴹ = Πᴹ ; lamᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e → lamᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e ; appᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e uᴹ a d → appᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e uᴹ a d
  ; Π[]ᴹ = λ l → refl ; lam[]ᴹ = λ where l refl refl e → refl
  ; app[]ᴹ = λ where l refl a refl refl f b g → refl
  ; Πβᴹ = λ where refl e a refl → refl
  ; Πηᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} {tᴹ} l e a d → opened-again Aᴹ Bᴹ tᴹ
  }
