module Valued.JoinedFunctions (Variables : Prop) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
import Terms.JoinedFunctions
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Families Variables

-- What a composition of functions is: a composition at every argument
module Join-functionᵛ {Γ : Conᵛ} {i : Nat} (F : Familyᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F))))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  A : Tyᵛ Γ i
  A = type-of (domᵛ F)
  B : Tyᵛ (Γ ▷ᵛ A) i
  B = type-of (codᵛ F)

  s⁺ : Int (⌊ Γ ⌋ ▷ ⌊ A ⌋ᵀ ▷I)
  s⁺ = s [ p ↑I ]I
  r⁺ : Int (⌊ Γ ⌋ ▷ ⌊ A ⌋ᵀ)
  r⁺ = r [ p ]I

  at : ∀ {Δ} (σ : Subᵛ Δ Γ) → Tmᵛ Δ (Πᵛ A B [ σ ]ᵛᵀ) → (v : Tmᵛ Δ (A [ σ ]ᵛᵀ)) → Tmᵛ Δ (B [ _,_[_]ᵛ {A = A} σ v refl ]ᵛᵀ)
  at σ t v = appᵛ {A = A [ σ ]ᵛᵀ} {B [ σ ↑ᵛ ]ᵛᵀ} t refl v refl

  argument-sides : Tmᵛ (Γ ▷ᵛ A ▷Iᵛ ▷Fᵛ s⁺) (B [ pIᵛ ∘ᵛ pFᵛ {r = s⁺} ]ᵛᵀ)
  argument-sides = at (pᵛ {A = A} ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = s⁺}) (u [ _↑Fᵛ {r = s} (pᵛ {A = A} ↑Iᵛ) ]ᵛ refl) (qᵛ refl [ pIᵛ ∘ᵛ pFᵛ {r = s⁺} ]ᵛ refl)

  base-function : Tmᵛ (Γ ▷ᵛ A) B
  base-function = at (pᵛ {A = A}) (a [ pᵛ ]ᵛ refl) (qᵛ refl)

  c' : s⁺ ≡ r⁺ [ pI ]I
  c' = cong (_[ p ↑I ]I) c

  meet : base-function [ pFᵛ {r = r⁺} ]ᵛ refl ≡ω argument-sides [ sides-startᵛ {r = r⁺} {s⁺} c' ]ᵛ refl
  meet = congω (λ v → at (pᵛ {A = A} ∘ᵛ pFᵛ {r = r⁺}) (v [ _↑Fᵛ {r = r} (pᵛ {A = A}) ]ᵛ refl) (qᵛ refl [ pFᵛ {r = r⁺} ]ᵛ refl)) b

  joined-functions : Tmᵛ Γ (Πᵛ A B)
  joined-functions = lamᵛ {A = A} {B} (compᵛ (codᵛ F) {r⁺} {s⁺} c' argument-sides base-function meet refl) refl

  -- Where the face is reached, the composition is where the sides finish.
  joined-reached : (f : r ≡ finish) → joined-functions ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joined-reached f = transω (congω (λ v → lamᵛ {A = A} {B} v refl) (comp-reachedᵛ {A = codᵛ F} {r⁺} {s⁺} {c'} {argument-sides} {base-function} {meet} (cong (_[ p ]I) f)))
    (Πηᵛ {A = A} {B} {u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl})
