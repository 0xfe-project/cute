module Valued.Numbers (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Numbers Variables using (ℕᶜ)
open import Valued.Contexts Variables

opaque
  unfolding pᵛ

  ℕᵛ : Tyᵛ Γᵛ zero
  ℕᵛ = both ℕ ℕᶜ

  syn-ℕ : ⌊ ℕᵛ {Γᵛ} ⌋ᵀ ≡ ℕ
  syn-ℕ = refl
  ℕ[]ᵛ : {σ : Subᵛ Δᵛ Γᵛ} → ℕᵛ [ σ ]ᵛᵀ ≡ω ℕᵛ
  ℕ[]ᵛ = refl
{-# REWRITE syn-ℕ ℕ[]ᵛ #-}
