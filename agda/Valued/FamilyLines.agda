open import Cubes.Decisions

module Valued.FamilyLines (decisions : Decisions) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves
open import Valued.Joins
open import Valued.Cubes
open import Valued.Operations
open import Valued.Packing
open import Valued.Terms
open import Valued.Points decisions
open import Valued.Kept decisions
open import Valued.Computed decisions
open import Valued.Families
open import Valued.OverCubes decisions

reached-lines : (F : Familyᵛ (yoᵛ (Ψ +)) i) (r : Int (cube Ψ)) → Unchangingᶠ (F [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᶠ) r → ∀ Φ (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → Same-lineᵛ F Φ (δ ↑I)
reached-lines F r c Φ δ f = congω (_[ on-point {r = r} δ f ]ᶠ) c
