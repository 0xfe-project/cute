open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V
import Fragment.Model.Contexts as W

module Fragment.Model.Universes (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Fragment.Contexts
open import Fragment.Universes
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Fragment.Model.Lifting S K L

record Universes : Setω₁ where
  field
    Uᴹ : (i : Nat) → Tyᴹ Γᴹ (suc i) (U i)
    Elᴹ : Tmᴹ Γᴹ (Uᴹ i) t → Tyᴹ Γᴹ i (El t)
    codeᴹ : Tyᴹ Γᴹ i A → (e : Xᴹ is Uᴹ {Γᴹ = Γᴹ} i) → Tmᴹ Γᴹ Xᴹ (code A (fstω e))
    U[]ᴹ : Uᴹ i [ σᴹ ]Tᴹ ≡ω Uᴹ i
    El[]ᴹ : {tᴹ : Tmᴹ Γᴹ (Uᴹ i) t} (e : Uᴹ i is Uᴹ i [ σᴹ ]Tᴹ) → Elᴹ tᴹ [ σᴹ ]Tᴹ ≡ω Elᴹ (tᴹ [ σᴹ ]ᴹ e)
    code[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Xᴹ : Tyᴹ Γᴹ (suc i) X} {Yᴹ : Tyᴹ Δᴹ (suc i) Y} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (e : Xᴹ is Uᴹ i) (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ) (e'' : Yᴹ is Uᴹ i) → codeᴹ Aᴹ e [ σᴹ ]ᴹ e' ≡ω codeᴹ (Aᴹ [ σᴹ ]Tᴹ) e''
    Elcodeᴹ : {Aᴹ : Tyᴹ Γᴹ i A} (e : Uᴹ i is Uᴹ i) → Elᴹ (codeᴹ Aᴹ e) ≡ω Aᴹ
    codeElᴹ : {tᴹ : Tmᴹ Γᴹ (Uᴹ i) t} {Xᴹ : Tyᴹ Γᴹ (suc i) X} (e : Xᴹ is Uᴹ i) (e' : Xᴹ is Uᴹ i [ idᴹ ]Tᴹ) →
      codeᴹ (Elᴹ tᴹ) e ≡ω tᴹ [ idᴹ ]ᴹ e'
    Upᴹ : Tyᴹ Γᴹ i A → Tyᴹ Γᴹ (suc i) (Up A)
    raiseᴹ : {Aᴹ : Tyᴹ Γᴹ i A} → Tmᴹ Γᴹ Aᴹ t → (e : Xᴹ is Upᴹ Aᴹ) → Tmᴹ Γᴹ Xᴹ (raise t (fstω e))
    lowerᴹ : {Aᴹ : Tyᴹ Γᴹ i A} → Tmᴹ Γᴹ Xᴹ t → (e : Xᴹ is Upᴹ Aᴹ) → (d : Dᴹ is Aᴹ) → Tmᴹ Γᴹ Dᴹ (lower t (fstω e) (fstω d))
    Up[]ᴹ : Upᴹ Aᴹ [ σᴹ ]Tᴹ ≡ω Upᴹ (Aᴹ [ σᴹ ]Tᴹ)
    raise[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {tᴹ : Tmᴹ Γᴹ Aᴹ t} {Xᴹ : Tyᴹ Γᴹ (suc i) X} {Yᴹ : Tyᴹ Δᴹ (suc i) Y} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (e : Xᴹ is Upᴹ Aᴹ) (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ) (e'' : Yᴹ is Upᴹ (Aᴹ [ σᴹ ]Tᴹ)) →
      raiseᴹ tᴹ e [ σᴹ ]ᴹ e' ≡ω raiseᴹ (tᴹ [ σᴹ ]ᴹ refl) e''
    lower[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Γᴹ (suc i) X} {Yᴹ : Tyᴹ Δᴹ i Y} {tᴹ : Tmᴹ Γᴹ Xᴹ t}
      {σᴹ : Subᴹ Δᴹ Γᴹ σ} (e : Xᴹ is Upᴹ Aᴹ) (d : Dᴹ is Aᴹ) (e' : Yᴹ is Dᴹ [ σᴹ ]Tᴹ) (e'' : Xᴹ [ σᴹ ]Tᴹ is Upᴹ (Aᴹ [ σᴹ ]Tᴹ))
      (d' : Yᴹ is Aᴹ [ σᴹ ]Tᴹ) → lowerᴹ {Aᴹ = Aᴹ} tᴹ e d [ σᴹ ]ᴹ e' ≡ω lowerᴹ (tᴹ [ σᴹ ]ᴹ refl) e'' d'
    Upβᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Dᴹ : Tyᴹ Γᴹ i D} {tᴹ : Tmᴹ Γᴹ Aᴹ t} {Xᴹ : Tyᴹ Γᴹ (suc i) X} (e e' : Xᴹ is Upᴹ Aᴹ) (d : Dᴹ is Aᴹ)
      (d' : Dᴹ is Aᴹ [ idᴹ ]Tᴹ) → lowerᴹ {Aᴹ = Aᴹ} (raiseᴹ tᴹ e) e' d ≡ω tᴹ [ idᴹ ]ᴹ d'
    Upηᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Γᴹ (suc i) X} {Yᴹ : Tyᴹ Γᴹ (suc i) Y} {tᴹ : Tmᴹ Γᴹ Xᴹ t}
      (e : Xᴹ is Upᴹ Aᴹ) (d : Dᴹ is Aᴹ) (e' : Yᴹ is Upᴹ Dᴹ) (e'' : Yᴹ is Xᴹ [ idᴹ ]Tᴹ) →
      raiseᴹ (lowerᴹ {Aᴹ = Aᴹ} tᴹ e d) e' ≡ω tᴹ [ idᴹ ]ᴹ e''
