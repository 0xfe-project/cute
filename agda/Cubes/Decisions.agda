module Cubes.Decisions where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Cubes.Cube

data ⊥ᵖ : Prop where

data Which (r s : Int Γ) : Set where
  by-first : r ≡ finish → Which r s
  by-second : s ≡ finish → Which r s

-- Whether a face is reached
data Reached? (r : Int Γ) : Set where
  is-reached : r ≡ finish → Reached? r
  not-reached : (r ≡ finish → ⊥ᵖ) → Reached? r

-- What has to be known about the faces of cubes. Files that use it do not have to import how it is shown.
record Decisions : Set where
  field
    decide : ∀ Ψ (r : Int (cube Ψ)) → Reached? r
    which : ∀ Ψ (r s : Int (cube Ψ)) → r ∪ s ≡ finish → Which r s
    ends-apart : ∀ Ψ → start {cube Ψ} ≡ finish → ⊥ᵖ
    same-on-face : ∀ Ψ (r : Int (cube Ψ)) {A : Ty (cube Ψ ▷F r) i} (t u : Tm (cube Ψ ▷F r) A) →
      (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → t [ γ ,F f ] refl ≡ u [ γ ,F f ] refl) → t ≡ u
