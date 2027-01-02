module Valued.Small (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Small
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Small Variables using (Unitᶜ; Emptyᶜ)
open import Valued.Contexts Variables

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
