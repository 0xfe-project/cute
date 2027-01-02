import Cubes.Decisions

module Moving.Transport (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Kan
open import Model.Sorts using (Σω; _,_; fstω)
open import Cubes.KanTypes Variables using (raw)
import Cubes.Splits
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Faces Variables decisions
open import Valued.Contexts Variables using (Whole-tm; both; pIᵛ)
open import Valued.Faces Variables using (pFᵛ)
open import Valued.Moves Variables using (type-of; transpᵛ; transp[]ᵛ; transp-reachedᵛ)
open import Model.Places sorts substitutions contexts
open import Model.Faces sorts substitutions contexts places
open Faces faces
open import Model.Transport sorts substitutions contexts places faces

opaque
  unfolding transpᵛ type-of pIᵛ pFᵛ

  transp-with : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {r : Int Γ} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {Dᴷ : Tyᴹ Γᴹ i D} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) (rᴹ : Intᴹ Γᴹ r) (c : Unchangingᴹ Aᴷ rᴹ) →
    Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) t → (d : Dᴷ is Aᴷ [ oneI finishᴹ ]Tᴹ) → Tmᴹ Γᴹ Dᴷ (transp A r (fstω c) t (fstω d))
  transp-with {Γᴹ = Γᴹ} {r = r} {Dᴷ = Dᴷ} Aᴷ rᴹ c tᴹ d = Whole-tm.val (transpᵛ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) r (kan-is c) (both _ tᴹ) {with-ty Dᴷ} (ty-is d))

  transp-with-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty (Γ ▷I) i} {r : Int Γ} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {X : Ty Δ i} {Dᴷ : Tyᴹ Γᴹ i D} {Xᴷ : Tyᴹ Δᴹ i X} {Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {rᴹ : Intᴹ Γᴹ r}
    (c : Unchangingᴹ Aᴷ rᴹ) {tᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) t} (d : Dᴷ is Aᴷ [ oneI finishᴹ ]Tᴹ) {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (e : Xᴷ is Dᴷ [ σᴹ ]Tᴹ)
    (c' : Unchangingᴹ (Aᴷ [ upI σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ)) (a : Aᴷ [ upI σᴹ ]Tᴹ [ oneI startᴹ ]Tᴹ is Aᴷ [ oneI startᴹ ]Tᴹ [ σᴹ ]Tᴹ) (d' : Xᴷ is Aᴷ [ upI σᴹ ]Tᴹ [ oneI finishᴹ ]Tᴹ) →
    _[_]ᴹ_ {Aᴹ = Dᴷ} {Bᴹ = Xᴷ} (transp-with {Dᴷ = Dᴷ} Aᴷ rᴹ c tᴹ d) σᴹ e ≡ω transp-with {Dᴷ = Xᴷ} (Aᴷ [ upI σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) c' (_[_]ᴹ_ {Aᴹ = Aᴷ [ oneI startᴹ ]Tᴹ} {Bᴹ = Aᴷ [ upI σᴹ ]Tᴹ [ oneI startᴹ ]Tᴹ} tᴹ σᴹ a) d'
  transp-with-[] {Γᴹ = Γᴹ} {Δᴹ} {r = r} {Dᴷ = Dᴷ} {Xᴷ} {Aᴷ} c {tᴹ} d {σᴹ = σᴹ} e c' a d' =
    value-of {Aᴷ = Xᴷ} (transp[]ᵛ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} {A = with-kan Aᴷ} {r} {kan-is c} {both _ tᴹ} {with-ty Dᴷ} {ty-is d} {with-sub σᴹ} {with-ty Xᴷ} {ty-is e})

  transp-with-reached : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {r : Int Γ} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {Dᴷ : Tyᴹ Γᴹ i D} {Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {rᴹ : Intᴹ Γᴹ r}
    (c : Unchangingᴹ Aᴷ rᴹ) {tᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) t} (d : Dᴷ is Aᴷ [ oneI finishᴹ ]Tᴹ) (f : rᴹ is-place finishᴹ) (e : Dᴷ is Aᴷ [ oneI startᴹ ]Tᴹ [ idᴹ ]Tᴹ) →
    _≡ω_ {A = Σω (Tm Γ D) (Tmᴹ Γᴹ Dᴷ)} (_ , transp-with {Dᴷ = Dᴷ} Aᴷ rᴹ c tᴹ d) (_ , _[_]ᴹ_ {Aᴹ = Aᴷ [ oneI startᴹ ]Tᴹ} {Bᴹ = Dᴷ} tᴹ idᴹ e)
  transp-with-reached {Γᴹ = Γᴹ} {r = r} {Dᴷ = Dᴷ} {Aᴷ} c {tᴹ} d f e = parts-of {Aᴷ = Dᴷ} (transp-reachedᵛ {Γᵛ = with-con Γᴹ} {A = with-kan Aᴷ} {r} {kan-is c} {both _ tᴹ} {with-ty Dᴷ} {ty-is d} (fstω f))

transport : Transport
transport = record
  { transpᴹ = λ {Dᴹ = Dᴷ} Aᴷ rᴹ c tᴹ d → transp-with {Dᴷ = Dᴷ} Aᴷ rᴹ c tᴹ d
  ; transp[]ᴹ = λ {Dᴹ = Dᴷ} {Xᴷ} {Aᴷ} {rᴹ} c {tᴹ} d {σᴹ = σᴹ} e c' a d' → transp-with-[] {Dᴷ = Dᴷ} {Xᴷ} {Aᴷ} {rᴹ} c {tᴹ} d {σᴹ = σᴹ} e c' a d'
  ; transp-reachedᴹ = λ {Dᴹ = Dᴷ} {Aᴷ} {rᴹ} c {tᴹ} d f e → transp-with-reached {Dᴷ = Dᴷ} {Aᴷ} {rᴹ} c {tᴹ} d f e
  }
