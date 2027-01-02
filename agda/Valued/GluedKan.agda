import Cubes.Decisions

module Valued.GluedKan (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Syntax.Glued
open import Cubes.Base Variables
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Cubes Variables
open import Valued.CubeLines Variables
open import Valued.Operations Variables
open import Valued.Packing Variables
open import Valued.Points Variables decisions
open import Valued.Lines Variables decisions
open import Valued.Kept Variables decisions
open import Valued.Packed Variables decisions
open import Valued.SameMoves Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedSides Variables decisions
open import Valued.GluedJoined Variables decisions
open import Valued.GluedLine Variables decisions
open import Valued.GluedMoves Variables decisions
open import Valued.GluedOperations Variables decisions
open import Valued.GluedOnTop Variables decisions hiding (joined-there)
import Valued.GluedOnTop
open Decisions decisions
open import Valued.GluedKeeps Variables decisions

-- Every line of a gluing in any context is determined in this way.
record Settled {Γ : Conᵛ} {i : Nat} {g : Gluingᵛ Γ i} (C : Carryingᵛ g) : Propω where
  field
    settled : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) → Determined {g = g [ σ ]ᴳᵛ} (C [ σ ]ᶜʸ)
open Settled public

_[_]ᵈᵗ : {Γ Δ : Conᵛ} {g : Gluingᵛ Γ i} {C : Carryingᵛ g} → Settled C → (σ : Subᵛ Δ Γ) → Settled {g = g [ σ ]ᴳᵛ} (C [ σ ]ᶜʸ)
settled (D [ σ ]ᵈᵗ) Ψ δ = settled D Ψ (σ ∘ᵛ δ)

-- The glued type with its operations
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (C : Carryingᵛ g) (D : Settled C) where
  glued-packed : Packed Γ i
  glued-packed = packed (Gluedᵛ g) (λ Ψ σ → glued-moves (g [ σ ]ᴳᵛ) (C [ σ ]ᶜʸ)) (λ Ψ σ Φ ρ → glued-moves-∥ (g [ σ ]ᴳᵛ) (C [ σ ]ᶜʸ) ρ) (λ Ψ σ → glued-moves-keep (g [ σ ]ᴳᵛ) (C [ σ ]ᶜʸ) (settled D Ψ σ))
  opaque
    Gluedᴷ : Kan Γ i
    Gluedᴷ = pack glued-packed

    Gluedᴷ-is : Gluedᴷ ≡ω pack glued-packed
    Gluedᴷ-is = refl

    Gluedᴷ-type : type-of Gluedᴷ ≡ω Gluedᵛ g
    Gluedᴷ-type = refl
{-# REWRITE Gluedᴷ-type #-}
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (C : Carryingᵛ g) (D : Settled C) where
  opaque
    unfolding Gluedᴷ

    Gluedᴷ-moved : (σ : Subᵛ Δᵛ Γ) → Gluedᴷ g C D [ σ ]ᴷᵛ ≡ω Gluedᴷ (g [ σ ]ᴳᵛ) (C [ σ ]ᶜʸ) (D [ σ ]ᵈᵗ)
    Gluedᴷ-moved σ = refl
Gluedᴷ-over : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) (D : Settled C) → movingᵛ (Gluedᴷ g C D) ≡ moving-by (glued-operations g C)
Gluedᴷ-over g C D = trans (with-moves (Gluedᴷ-is g C D)) (cong (moving _) (trans (moves-pack (glued-packed g C D)) (glued-moves-is g C)))
  where
  with-moves : ∀ {Ψ i} {A B : Kan (yoᵛ Ψ) i} → A ≡ω B → movingᵛ A ≡ movingᵛ B
  with-moves refl = refl
-- Where the face is reached, the glued type is the type given there, with the same operations.
Gluedᴷ-reached : (g : Gluingᵛ Γᵛ i) (C : Carryingᵛ g) (D : Settled C) (f : faceᵛ g ≡ finish) → Gluedᴷ g C D ≡ω top-ofᵛ g f
Gluedᴷ-reached g C D f = kans-equal (Glued-reached ⌊ g ⌋ᴳ f) λ Ψ γ x → transω (Gluedᴷ-moved g C D (fromᵛ x)) (reached-there (g [ fromᵛ x ]ᴳᵛ) (C [ fromᵛ x ]ᶜʸ) _ (cong (_[ ⌊ fromᵛ x ⌋ˢ ]I) f))
  where
  reached-there : ∀ {Ψ} (g : Gluingᵛ (yoᵛ Ψ) _) (C : Carryingᵛ g) (D : Settled C) (f : faceᵛ g ≡ finish) → Gluedᴷ g C D ≡ω top-ofᵛ g f
  reached-there g C D f = moving-equal (trans (Gluedᴷ-over g C D) (reached-moving g C f))
