module Valued.Numbers where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Cubes.Numbers using (ℕᶜ)
open import Valued.Contexts

opaque
  unfolding pᵛ

  ℕᵛ : Tyᵛ Γᵛ zero
  ℕᵛ = both ℕ ℕᶜ

  syn-ℕ : ⌊ ℕᵛ {Γᵛ} ⌋ᵀ ≡ ℕ
  syn-ℕ = refl
  ℕ[]ᵛ : {σ : Subᵛ Δᵛ Γᵛ} → ℕᵛ [ σ ]ᵛᵀ ≡ω ℕᵛ
  ℕ[]ᵛ = refl
{-# REWRITE syn-ℕ ℕ[]ᵛ #-}
