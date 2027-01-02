open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W
import Model.Places as R
import Model.Faces as E

module Model.Transport (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) (P : R.Places S K L) (F : E.Faces S K L P) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Model.Lifting S K L
open R S K L
open Places P
open E S K L P
open Faces F

-- The line of types stays the same where the place is at the finish.
Unchangingᴹ : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {r : Int Γ} → Tyᴹ (Γᴹ ▷Iᴹ) i A → Intᴹ Γᴹ r → Prop
Unchangingᴹ Aᴹ rᴹ = Aᴹ [ upI (pFᴹ {rᴹ = rᴹ}) ]Tᴹ is Aᴹ [ (pFᴹ {rᴹ = rᴹ} ∘ᴹ pIᴹ) ,Iᴹ startᴹ ]Tᴹ

record Transport : Setω₁ where
  field
    transpᴹ : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {r : Int Γ} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {Dᴹ : Tyᴹ Γᴹ i D} (Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A) (rᴹ : Intᴹ Γᴹ r) (c : Unchangingᴹ Aᴹ rᴹ) →
      Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) t → (d : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ) → Tmᴹ Γᴹ Dᴹ (transp A r (fstω c) t (fstω d))
    transp[]ᴹ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty (Γ ▷I) i} {r : Int Γ} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {X : Ty Δ i} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Δᴹ i X} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {rᴹ : Intᴹ Γᴹ r}
      (c : Unchangingᴹ Aᴹ rᴹ) {tᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) t} (d : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ) {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (e : Xᴹ is Dᴹ [ σᴹ ]Tᴹ)
      (c' : Unchangingᴹ (Aᴹ [ upI σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ)) (a : Aᴹ [ upI σᴹ ]Tᴹ [ oneI startᴹ ]Tᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ σᴹ ]Tᴹ) (d' : Xᴹ is Aᴹ [ upI σᴹ ]Tᴹ [ oneI finishᴹ ]Tᴹ) →
      transpᴹ Aᴹ rᴹ c tᴹ d [ σᴹ ]ᴹ e ≡ω transpᴹ (Aᴹ [ upI σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) c' (tᴹ [ σᴹ ]ᴹ a) d'
    transp-reachedᴹ : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {r : Int Γ} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {Dᴹ : Tyᴹ Γᴹ i D} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {rᴹ : Intᴹ Γᴹ r}
      (c : Unchangingᴹ Aᴹ rᴹ) {tᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) t} (d : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ) (f : rᴹ is-place finishᴹ) (e : Dᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ idᴹ ]Tᴹ) →
      _≡ω_ {A = Σω (Tm Γ D) (Tmᴹ Γᴹ Dᴹ)} (_ , transpᴹ Aᴹ rᴹ c tᴹ d) (_ , tᴹ [ idᴹ ]ᴹ e)
