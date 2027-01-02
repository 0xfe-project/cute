module Terms.JoinedFunctions where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan

-- What a composition of functions is: a composition at every argument
module Compose-function {Γ : Con} {i : Nat} (F : Family Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Π (dom F) (cod F) [ pI ∘ pF ]T)) (a : Tm Γ (Π (dom F) (cod F)))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
  A = dom F
  B = cod F

  -- A function at an argument
  at : ∀ {Δ} (σ : Sub Δ Γ) → Tm Δ (Π A B [ σ ]T) → (v : Tm Δ (A [ σ ]T)) → Tm Δ (B [ σ , v [ refl ] ]T)
  at σ t v = app {A = A [ σ ]T} {B [ σ ↑ ]T} t refl v refl

  argument-sides : Tm (Γ ▷ A ▷I ▷F s [ p ↑I ]I) (B [ pI ∘ pF ]T)
  argument-sides = at (p ∘ pI ∘ pF) (u [ p ↑I ↑F ] refl) (q refl [ pI ∘ pF ] refl)

  base-function : Tm (Γ ▷ A) B
  base-function = at p (a [ p ] refl) (q refl)

  c' : s [ p {A = A} ↑I ]I ≡ r [ p ]I [ pI ]I
  c' = cong (_[ p ↑I ]I) c

  meet : base-function [ pF {r = r [ p ]I} ] refl ≡ argument-sides [ sides-start {r = r [ p ]I} c' ] refl
  meet = cong (λ v → at (p ∘ pF) (v [ p ↑F ] refl) (q refl [ pF ] refl)) b

  joined-functions : Tm Γ (Π A B)
  joined-functions = lam {A = A} {B} (comp {A = B} {r [ p ]I} {s [ p ↑I ]I} c' argument-sides base-function meet refl) refl
