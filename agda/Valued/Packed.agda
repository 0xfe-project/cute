import Cubes.Decisions

module Valued.Packed (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables
open import Valued.Contexts Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.Packing Variables
open import Valued.Kept Variables decisions

opaque
  unfolding movesᵛ pack

  -- The operations of a type that was given with them
  moves-pack : (P : Packed (yoᵛ Ψ) i) → movesᵛ (pack P) ≡ operate P Ψ idᵛ
  moves-pack P = refl
