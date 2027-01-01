open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V
import Fragment.Model.Contexts as W

module Fragment.Model.Places (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Fragment.Contexts
open import Fragment.Places
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L

infix 4 _is-place_
_is-place_ : {Γᴹ : Conᴹ Γ} {r s : Int Γ} → Intᴹ Γᴹ r → Intᴹ Γᴹ s → Prop
_is-place_ {Γ = Γ} {Γᴹ = Γᴹ} {r} {s} rᴹ sᴹ = _≡ω_ {A = Σω (Int Γ) (Intᴹ Γᴹ)} (r , rᴹ) (s , sᴹ)

variable
  s : Int Γ
  sᴹ : Intᴹ Γᴹ s

record Places : Setω₁ where
  infixl 6 _∪ᴹ_
  infixl 7 _∩ᴹ_
  field
    oppositeᴹ : Intᴹ Γᴹ r → Intᴹ Γᴹ (opposite r)
    _∪ᴹ_ : Intᴹ Γᴹ r → Intᴹ Γᴹ s → Intᴹ Γᴹ (r ∪ s)
    _∩ᴹ_ : Intᴹ Γᴹ r → Intᴹ Γᴹ s → Intᴹ Γᴹ (r ∩ s)
    opposite[]ᴹ : oppositeᴹ rᴹ [ σᴹ ]Iᴹ is-place oppositeᴹ (rᴹ [ σᴹ ]Iᴹ)
    ∪[]ᴹ : (rᴹ ∪ᴹ sᴹ) [ σᴹ ]Iᴹ is-place rᴹ [ σᴹ ]Iᴹ ∪ᴹ sᴹ [ σᴹ ]Iᴹ
    ∩[]ᴹ : (rᴹ ∩ᴹ sᴹ) [ σᴹ ]Iᴹ is-place rᴹ [ σᴹ ]Iᴹ ∩ᴹ sᴹ [ σᴹ ]Iᴹ
    opposite-startᴹ : oppositeᴹ (startᴹ {Γᴹ = Γᴹ}) is-place finishᴹ
    opposite-finishᴹ : oppositeᴹ (finishᴹ {Γᴹ = Γᴹ}) is-place startᴹ
    opposite-oppositeᴹ : oppositeᴹ (oppositeᴹ rᴹ) is-place rᴹ
    opposite-∪ᴹ : oppositeᴹ (rᴹ ∪ᴹ sᴹ) is-place oppositeᴹ rᴹ ∩ᴹ oppositeᴹ sᴹ
    opposite-∩ᴹ : oppositeᴹ (rᴹ ∩ᴹ sᴹ) is-place oppositeᴹ rᴹ ∪ᴹ oppositeᴹ sᴹ
    start-∪ᴹ : startᴹ ∪ᴹ rᴹ is-place rᴹ
    ∪-startᴹ : rᴹ ∪ᴹ startᴹ is-place rᴹ
    finish-∪ᴹ : finishᴹ ∪ᴹ rᴹ is-place finishᴹ
    ∪-finishᴹ : rᴹ ∪ᴹ finishᴹ is-place finishᴹ
    start-∩ᴹ : startᴹ ∩ᴹ rᴹ is-place startᴹ
    ∩-startᴹ : rᴹ ∩ᴹ startᴹ is-place startᴹ
    finish-∩ᴹ : finishᴹ ∩ᴹ rᴹ is-place rᴹ
    ∩-finishᴹ : rᴹ ∩ᴹ finishᴹ is-place rᴹ
    ∪-swapᴹ : (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ Γᴹ s) → rᴹ ∪ᴹ sᴹ is-place sᴹ ∪ᴹ rᴹ
    ∪-regroupᴹ : {r s t : Int Γ} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ Γᴹ s) (tᴹ : Intᴹ Γᴹ t) → (rᴹ ∪ᴹ sᴹ) ∪ᴹ tᴹ is-place rᴹ ∪ᴹ (sᴹ ∪ᴹ tᴹ)
    ∪-absorbsᴹ : (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ Γᴹ s) → rᴹ ∪ᴹ (rᴹ ∩ᴹ sᴹ) is-place rᴹ
    ∩-over-∪ᴹ : {r s t : Int Γ} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ Γᴹ s) (tᴹ : Intᴹ Γᴹ t) →
      rᴹ ∩ᴹ (sᴹ ∪ᴹ tᴹ) is-place (rᴹ ∩ᴹ sᴹ) ∪ᴹ (rᴹ ∩ᴹ tᴹ)
