import Cubes.Decisions

module Valued.SmallTypes (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Small
open import Cubes.SmallMoves Variables decisions using (unit-type; empty-type)
open import Valued.Contexts Variables
open import Valued.Moves Variables
open import Valued.Small Variables

-- The unit type, with how its elements move
opaque
  unfolding _[_]ᴷᵛ Unitᵛ

  Unitᴷ : Kan Γᵛ zero
  Unitᴷ = both Unit unit-type

  Unitᴷ-[] : (σ : Subᵛ Δᵛ Γᵛ) → Unitᴷ [ σ ]ᴷᵛ ≡ω Unitᴷ
  Unitᴷ-[] σ = refl

  Unitᴷ-type : type-of (Unitᴷ {Γᵛ}) ≡ω Unitᵛ
  Unitᴷ-type = refl
  Unitᴷ[] : {σ : Subᵛ Δᵛ Γᵛ} → Unitᴷ [ σ ]ᴷᵛ ≡ω Unitᴷ
  Unitᴷ[] = refl
{-# REWRITE Unitᴷ-type Unitᴷ[] #-}

-- The empty type, with how its elements move
opaque
  unfolding _[_]ᴷᵛ Emptyᵛ

  Emptyᴷ : Kan Γᵛ zero
  Emptyᴷ = both Empty empty-type

  Emptyᴷ-[] : (σ : Subᵛ Δᵛ Γᵛ) → Emptyᴷ [ σ ]ᴷᵛ ≡ω Emptyᴷ
  Emptyᴷ-[] σ = refl

  Emptyᴷ-type : type-of (Emptyᴷ {Γᵛ}) ≡ω Emptyᵛ
  Emptyᴷ-type = refl
  Emptyᴷ[] : {σ : Subᵛ Δᵛ Γᵛ} → Emptyᴷ [ σ ]ᴷᵛ ≡ω Emptyᴷ
  Emptyᴷ[] = refl
{-# REWRITE Emptyᴷ-type Emptyᴷ[] #-}
