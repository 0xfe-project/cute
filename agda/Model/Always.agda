open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W
import Model.Places as R
import Model.Faces as E

module Model.Always (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) (P : R.Places S K L) (F : E.Faces S K L P) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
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

record Always : Setω₁ where
  field
    alwaysᴹ : {r : Int (Γ ▷I)} → Intᴹ (Γᴹ ▷Iᴹ) r → Intᴹ Γᴹ (always r)
    always[]ᴹ : {r : Int (Γ ▷I)} {rᴹ : Intᴹ (Γᴹ ▷Iᴹ) r} {σᴹ : Subᴹ Δᴹ Γᴹ σ} → alwaysᴹ rᴹ [ σᴹ ]Iᴹ is-place alwaysᴹ (rᴹ [ upI σᴹ ]Iᴹ)
    always-startᴹ : alwaysᴹ (startᴹ {Γᴹ = Γᴹ ▷Iᴹ}) is-place startᴹ
    always-finishᴹ : alwaysᴹ (finishᴹ {Γᴹ = Γᴹ ▷Iᴹ}) is-place finishᴹ
    always-sameᴹ : (rᴹ : Intᴹ Γᴹ r) → alwaysᴹ (rᴹ [ pIᴹ ]Iᴹ) is-place rᴹ
    always-opposite-sameᴹ : (rᴹ : Intᴹ Γᴹ r) → alwaysᴹ (oppositeᴹ (rᴹ [ pIᴹ ]Iᴹ)) is-place oppositeᴹ rᴹ
    always-∪ᴹ : {r s : Int (Γ ▷I)} {rᴹ : Intᴹ (Γᴹ ▷Iᴹ) r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s} → alwaysᴹ (rᴹ ∪ᴹ sᴹ) is-place alwaysᴹ rᴹ ∪ᴹ alwaysᴹ sᴹ
    always-∩ᴹ : {r s : Int (Γ ▷I)} {rᴹ : Intᴹ (Γᴹ ▷Iᴹ) r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s} → alwaysᴹ (rᴹ ∩ᴹ sᴹ) is-place alwaysᴹ rᴹ ∩ᴹ alwaysᴹ sᴹ
    always-lineᴹ : alwaysᴹ (qIᴹ {Γᴹ = Γᴹ}) is-place startᴹ
    always-opposite-lineᴹ : alwaysᴹ (oppositeᴹ (qIᴹ {Γᴹ = Γᴹ})) is-place startᴹ
    everywhereᴹ : {r : Int (Γ ▷I)} (rᴹ : Intᴹ (Γᴹ ▷Iᴹ) r) → rᴹ [ upI (pFᴹ {rᴹ = alwaysᴹ rᴹ}) ]Iᴹ is-place finishᴹ
