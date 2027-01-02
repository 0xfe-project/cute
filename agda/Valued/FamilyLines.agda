import Cubes.Decisions

module Valued.FamilyLines (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Cubes Variables
open import Valued.Operations Variables
open import Valued.Packing Variables
open import Valued.Terms Variables
open import Valued.Points Variables decisions
open import Valued.Kept Variables decisions
open import Valued.Computed Variables decisions
open import Valued.Families Variables
open import Valued.OverCubes Variables decisions

reached-lines : (F : Familyᵛ (yoᵛ (Ψ +)) i) (r : Int (cube Ψ)) → Unchangingᶠ (F [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᶠ) r → ∀ Φ (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → Same-lineᵛ F Φ (δ ↑I)
reached-lines F r c Φ δ f = congω (_[ on-point {r = r} δ f ]ᶠ) c
