import Cubes.Decisions

module Valued.Restrict (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Cubes.Base Variables
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Valued.Contexts Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.Kept Variables decisions

-- A type over a cube with its operations, over a cube that replaces the places
restrict : Moving Ψ i → (ρ : Φ ⇒ Ψ) → Moving Φ i
restrict (moving (about T L) M) ρ = moving (about (T [ ρ ]T) (L ∥ ρ)) (M ∥ᴷ ρ)

same-types-move : {A B : Kan (yoᵛ Ψ) i} → A ≡ω B → movingᵛ A ≡ movingᵛ B
same-types-move refl = refl
