import Cubes.Decisions

module Valued.OverCubes (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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

-- A cube with one more place, as a cube followed by a place
to-line : ∀ Ψ → Subᵛ (yoᵛ (Ψ +)) (yoᵛ Ψ ▷Iᵛ)
to-line Ψ = onᵛ pI ,Iᵛ qI

opaque
  unfolding onᵛ pᵛ

  line-same : ∀ Ψ → idᵛ ≡ω to-line Ψ ∘ᵛ onᵛ {yoᵛ Ψ ▷Iᵛ} {Ψ +} id
  line-same Ψ = refl

-- An equation between transport and another term holds if it holds over every cube.
transp-everywhere : (K : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ K r) (t : Tmᵛ Γᵛ (type-of K [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (u : Tmᵛ Γᵛ (type-of K [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)) →
  ⌊ u ⌋ᵗ ≡ transp ⌊ type-of K ⌋ᵀ r (syn-unchanging {A = K} {r} k) ⌊ t ⌋ᵗ refl →
  (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γᵛ) → transpᵛ (K [ σ ↑Iᵛ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = K} {r} k σ) (t [ σ ]ᵛ refl) refl ≡ω u [ σ ]ᵛ refl) → transpᵛ K r k t refl ≡ω u
transp-everywhere K r k t u e h = equal-over-cubes _ _ (sym e) h

-- A point of a face, with the line over it
on-point : {r : Int (cube Ψ)} (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → Subᵛ (yoᵛ (Φ +)) (yoᵛ Ψ ▷Fᵛ r ▷Iᵛ)
on-point {r = r} δ f = _,Fᵛ_ {r = r} (onᵛ (δ ∘ pI)) (cong (_[ pI ]I) f) ,Iᵛ qI

