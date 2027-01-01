open import Fragment.Contexts

module Fragment.FunctionShapes (Ω : Con) where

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

private variable
  k : Nat

-- Applying the same function to the same element gives the same value.
equal-functions : {A : Ty Ω i} {B : Ty (Ω ▷ A) j} {s : k ≡ larger i j} {V : Tm Ω A → Set (lev i)} {W : (a : Tm Ω A) → V a → Tm Ω (B [ ⟨ a ⟩ ]T) → Set (lev j)} {f g : Tm Ω (Π A B s)}
  (e : f ≡ g) (u : ∀ a v → W a v (app {s = s} f refl a refl)) → carry₀ (λ h _ → ∀ a v → W a v (app {s = s} h refl a refl)) u e ≡ λ a v → carry₀ (λ b _ → W a v b) (u a v) (cong (λ h → app {s = s} h refl a refl) e)
equal-functions refl u = refl

Π-of : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} (Aᴹ : Shapes Γᴹ i A) → Shapes (Γᴹ ▷ᴹ Aᴹ) j B → (s : k ≡ larger i j) → Same k (larger i j) → Shapes Γᴹ k (Π A B s)
Π-of {A = A} {B} Aᴹ Bᴹ s same = shapes λ γ x → shape (functions (A [ γ ]T) (B [ γ ↑ ]T))
  (λ f → (a : Tm Ω (A [ γ ]T)) (v : Values (at Aᴹ γ x) a) → Values (at Bᴹ (γ , a [ refl ]) (extended x v)) (app {s = s} f refl a refl))
  (λ f a v → some (at Bᴹ (γ , a [ refl ]) (extended x v)) (app {s = s} f refl a refl))

Πᴹ : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} (Aᴹ : Shapes Γᴹ i A) → Shapes (Γᴹ ▷ᴹ Aᴹ) j B → (s : k ≡ larger i j) → Shapes Γᴹ k (Π A B s)
Πᴹ Aᴹ Bᴹ s = Π-of Aᴹ Bᴹ s (known s)

lam-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {t : Tm (Γ ▷ A) B} (e : C ≡ Π A B s) (γ : Sub Ω Γ) →
  at-type (cong (_[ γ ]T) e) (lam {A = A} {B} {s} t refl [ γ ] refl) ≡ lam {s = s} t e [ γ ] refl
lam-written refl γ = refl

lam-of : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {Cᴹ : Shapes Γᴹ k C} {t : Tm (Γ ▷ A) B} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) j B} →
  Value (Γᴹ ▷ᴹ Aᴹ) Bᴹ t → (m : Same k (larger i j)) (e : Cᴹ is Π-of Aᴹ Bᴹ s m) → Value Γᴹ Cᴹ (lam {s = s} t (fstω e))
lam-of {A = A} {B} {s} {t = t} {Aᴹ} {Bᴹ} tᴹ same e = value λ γ x → carried {Aᴹ = Π-of Aᴹ Bᴹ s same} e γ x {lam {A = A} {B} {s} t refl [ γ ] refl} (lam-written {s = s} {t = t} (fstω e) γ)
  λ a v → of tᴹ (γ , a [ refl ]) (extended x v)

app-written : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ C} (e : C ≡ Π A B s) (u : Tm Γ A) (d : D ≡ B [ ⟨ u ⟩ ]T) (γ : Sub Ω Γ) →
  at-type (cong (_[ γ ]T) d) (app {A = A [ γ ]T} {B [ γ ↑ ]T} {s} (at-type (cong (_[ γ ]T) (sym e)) (t [ γ ] refl)) refl (u [ γ ] refl) refl) ≡ app {s = s} t e u d [ γ ] refl
app-written refl u refl γ = refl

app-of : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {Cᴹ : Shapes Γᴹ k C} {Dᴹ : Shapes Γᴹ j D} {t : Tm Γ C} {u : Tm Γ A}
  {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) j B} → Value Γᴹ Cᴹ t → (m : Same k (larger i j)) (e : Cᴹ is Π-of Aᴹ Bᴹ s m) (uᴹ : Value Γᴹ Aᴹ u) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ)
  (d : Dᴹ is Bᴹ [ one uᴹ a ]Tᴹ) → Value Γᴹ Dᴹ (app {s = s} t (fstω e) u (fstω d))
app-of {s = s} {t = t} {u} {Aᴹ} {Bᴹ} tᴹ same e uᴹ a d = value λ γ x → carried {Aᴹ = Bᴹ [ one uᴹ a ]Tᴹ} d γ x (app-written {s = s} {t = t} (fstω e) u (fstω d) γ)
  (carried {Bᴹ = Π-of Aᴹ Bᴹ s same} (symω e) γ x refl (of tᴹ γ x) (u [ γ ] refl) (of uᴹ γ x))

opened-again : {Γᴹ : Worlds Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} (Aᴹ : Shapes Γᴹ i A) (Bᴹ : Shapes (Γᴹ ▷ᴹ Aᴹ) j B) {t : Tm Γ (Π A B refl)} (tᴹ : Value Γᴹ (Πᴹ Aᴹ Bᴹ refl) t) →
  _≡ω_ {A = Σω (Tm Γ (Π A B refl)) (Value Γᴹ (Πᴹ Aᴹ Bᴹ refl))}
    (lam {s = refl} (app (t [ p ] refl) refl (q refl) refl) refl , value λ γ x a v → of tᴹ γ x a v) (t , tᴹ)
opened-again {Γᴹ = Γᴹ} {A} {B} Aᴹ Bᴹ {t} tᴹ = again (value λ γ x a v → of tᴹ γ x a v) tᴹ (Πη {A = A} {B} {refl} {t})
  λ γ x → equal-functions {s = refl} {W = λ a v → Values (at Bᴹ (γ , a [ refl ]) (extended x v))} (cong (λ u → u [ γ ] refl) (Πη {A = A} {B} {refl} {t})) (of tᴹ γ x)

functions-model : Functions
functions-model = record
  { Πᴹ = Πᴹ ; lamᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} {s} tᴹ e → lam-of {Aᴹ = Aᴹ} {Bᴹ} tᴹ (known s) e ; appᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} {s} tᴹ e uᴹ a d → app-of {Aᴹ = Aᴹ} {Bᴹ} tᴹ (known s) e uᴹ a d
  ; Π[]ᴹ = λ where {s = refl} l → refl
  ; lam[]ᴹ = λ where {s = refl} l refl refl e → refl
  ; app[]ᴹ = λ where {s = refl} l refl a refl refl f b g → refl
  ; Πβᴹ = λ where {s = refl} refl e a refl → refl
  ; Πηᴹ = λ where {Aᴹ = Aᴹ} {Bᴹ} {refl} {tᴹ = tᴹ} l e a d → opened-again Aᴹ Bᴹ tᴹ
  }
