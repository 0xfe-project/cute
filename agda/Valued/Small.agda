module Valued.Small where

open import Equality
open import Syntax.Contexts
open import Syntax.Small
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Cubes.Small using (Unitᶜ; Emptyᶜ)
open import Valued.Contexts

opaque
  unfolding pᵛ

  Unitᵛ : Tyᵛ Γᵛ zero
  Unitᵛ = both Unit Unitᶜ

  syn-Unit : ⌊ Unitᵛ {Γᵛ} ⌋ᵀ ≡ Unit
  syn-Unit = refl
  Unit[]ᵛ : {σ : Subᵛ Δᵛ Γᵛ} → Unitᵛ [ σ ]ᵛᵀ ≡ω Unitᵛ
  Unit[]ᵛ = refl

  Emptyᵛ : Tyᵛ Γᵛ zero
  Emptyᵛ = both Empty Emptyᶜ

  syn-Empty : ⌊ Emptyᵛ {Γᵛ} ⌋ᵀ ≡ Empty
  syn-Empty = refl
  Empty[]ᵛ : {σ : Subᵛ Δᵛ Γᵛ} → Emptyᵛ [ σ ]ᵛᵀ ≡ω Emptyᵛ
  Empty[]ᵛ = refl
{-# REWRITE syn-Unit Unit[]ᵛ syn-Empty Empty[]ᵛ #-}
