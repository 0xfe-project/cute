open import Cubes.Decisions

module Valued.Packed (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Cubes.Base
open import Valued.Contexts
open import Valued.Moves
open import Valued.Cubes
open import Valued.Packing
open import Valued.Kept decisions

opaque
  unfolding movesᵛ pack

  -- The operations of a type that was given with them
  moves-pack : (P : Packed (yoᵛ Ψ) i) → movesᵛ (pack P) ≡ operate P Ψ idᵛ
  moves-pack P = refl
