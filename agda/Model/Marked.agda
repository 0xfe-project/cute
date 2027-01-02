open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W

module Model.Marked (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Syntax.Contexts
open import Syntax.Marked
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Model.Lifting S K L

private variable
  m : Nat

record MarkedTypes : Setω₁ where
  field
    Markedᴹ : (m : Nat) → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i (Marked m A)
    markᴹ : {Aᴹ : Tyᴹ Γᴹ i A} → Tmᴹ Γᴹ Aᴹ t → (e : Xᴹ is Markedᴹ m Aᴹ) → Tmᴹ Γᴹ Xᴹ (mark t (fstω e))
    unmarkᴹ : {Aᴹ : Tyᴹ Γᴹ i A} → Tmᴹ Γᴹ Xᴹ t → (e : Xᴹ is Markedᴹ m Aᴹ) → (d : Dᴹ is Aᴹ) → Tmᴹ Γᴹ Dᴹ (unmark t (fstω e) (fstω d))
    Marked[]ᴹ : Markedᴹ m Aᴹ [ σᴹ ]Tᴹ ≡ω Markedᴹ m (Aᴹ [ σᴹ ]Tᴹ)
    mark[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {tᴹ : Tmᴹ Γᴹ Aᴹ t} {Xᴹ : Tyᴹ Γᴹ i X} {Yᴹ : Tyᴹ Δᴹ i Y} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (e : Xᴹ is Markedᴹ m Aᴹ) (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ) (e'' : Yᴹ is Markedᴹ m (Aᴹ [ σᴹ ]Tᴹ)) →
      markᴹ tᴹ e [ σᴹ ]ᴹ e' ≡ω markᴹ (tᴹ [ σᴹ ]ᴹ refl) e''
    unmark[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Γᴹ i X} {Yᴹ : Tyᴹ Δᴹ i Y} {tᴹ : Tmᴹ Γᴹ Xᴹ t}
      {σᴹ : Subᴹ Δᴹ Γᴹ σ} (e : Xᴹ is Markedᴹ m Aᴹ) (d : Dᴹ is Aᴹ) (e' : Yᴹ is Dᴹ [ σᴹ ]Tᴹ) (e'' : Xᴹ [ σᴹ ]Tᴹ is Markedᴹ m (Aᴹ [ σᴹ ]Tᴹ))
      (d' : Yᴹ is Aᴹ [ σᴹ ]Tᴹ) → unmarkᴹ {Aᴹ = Aᴹ} tᴹ e d [ σᴹ ]ᴹ e' ≡ω unmarkᴹ (tᴹ [ σᴹ ]ᴹ refl) e'' d'
    Markedβᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Dᴹ : Tyᴹ Γᴹ i D} {tᴹ : Tmᴹ Γᴹ Aᴹ t} {Xᴹ : Tyᴹ Γᴹ i X} (e e' : Xᴹ is Markedᴹ m Aᴹ) (d : Dᴹ is Aᴹ)
      (d' : Dᴹ is Aᴹ [ idᴹ ]Tᴹ) → unmarkᴹ {Aᴹ = Aᴹ} (markᴹ tᴹ e) e' d ≡ω tᴹ [ idᴹ ]ᴹ d'
    Markedηᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Γᴹ i X} {Yᴹ : Tyᴹ Γᴹ i Y} {tᴹ : Tmᴹ Γᴹ Xᴹ t}
      (e : Xᴹ is Markedᴹ m Aᴹ) (d : Dᴹ is Aᴹ) (e' : Yᴹ is Markedᴹ m Dᴹ) (e'' : Yᴹ is Xᴹ [ idᴹ ]Tᴹ) →
      markᴹ (unmarkᴹ {Aᴹ = Aᴹ} tᴹ e d) e' ≡ω tᴹ [ idᴹ ]ᴹ e''
