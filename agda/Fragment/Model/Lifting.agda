open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V
import Fragment.Model.Contexts as W

module Fragment.Model.Lifting (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Fragment.Contexts
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L


Lifts : {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) (σᴹ : Subᴹ Δᴹ Γᴹ σ) → Prop
Lifts Aᴹ σᴹ = Aᴹ [ σᴹ ]Tᴹ [ pᴹ {Aᴹ = Aᴹ [ σᴹ ]Tᴹ} ]Tᴹ is Aᴹ [ σᴹ ∘ᴹ pᴹ ]Tᴹ

up : (Aᴹ : Tyᴹ Γᴹ i A) (σᴹ : Subᴹ Δᴹ Γᴹ σ) → Lifts Aᴹ σᴹ → Subᴹ (Δᴹ ▷ᴹ Aᴹ [ σᴹ ]Tᴹ) (Γᴹ ▷ᴹ Aᴹ) (σ ↑)
up Aᴹ σᴹ e = (σᴹ ∘ᴹ pᴹ) ,ᴹ qᴹ refl [ e ]

upI : Subᴹ Δᴹ Γᴹ σ → Subᴹ (Δᴹ ▷Iᴹ) (Γᴹ ▷Iᴹ) (σ ↑I)
upI σᴹ = (σᴹ ∘ᴹ pIᴹ) ,Iᴹ qIᴹ

one : {Aᴹ : Tyᴹ Γᴹ i A} → Tmᴹ Γᴹ Aᴹ t → Aᴹ is Aᴹ [ idᴹ ]Tᴹ → Subᴹ Γᴹ (Γᴹ ▷ᴹ Aᴹ) ⟨ t ⟩
one tᴹ e = idᴹ ,ᴹ tᴹ [ e ]

oneI : Intᴹ Γᴹ r → Subᴹ Γᴹ (Γᴹ ▷Iᴹ) ⟨ r ⟩I
oneI rᴹ = idᴹ ,Iᴹ rᴹ
