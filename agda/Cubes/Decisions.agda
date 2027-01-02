module Cubes.Decisions (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Cubes.Cube Variables

data ⊥ᵖ : Prop where

data Which (r s : Int Γ) : Set where
  by-first : r ≡ finish → Which r s
  by-second : s ≡ finish → Which r s

-- Whether a face is reached
data Reached? (r : Int Γ) : Set where
  is-reached : r ≡ finish → Reached? r
  not-reached : (r ≡ finish → ⊥ᵖ) → Reached? r

-- How a place of a cube is made
data Shaped : (Ψ : Cube) → Int (cube Ψ) → Prop where
  start-shaped : ∀ {Ψ} → Shaped Ψ start
  finish-shaped : ∀ {Ψ} → Shaped Ψ finish
  newest-shaped : ∀ {Ψ} → Shaped (Ψ +) qI
  opposite-shaped : ∀ {Ψ} → Shaped (Ψ +) (opposite qI)
  older-shaped : ∀ {Ψ} {r : Int (cube Ψ)} → Shaped Ψ r → Shaped (Ψ +) (r [ pI ]I)
  under-shaped : ∀ {Ψ} {A : Ty (cube Ψ) i} {o : Variables} {r : Int (cube Ψ)} → Shaped Ψ r → Shaped (Ψ & A [ o ]) (r [ p ]I)
  union-shaped : ∀ {Ψ} {r s : Int (cube Ψ)} → Shaped Ψ r → Shaped Ψ s → Shaped Ψ (r ∪ s)
  meet-shaped : ∀ {Ψ} {r s : Int (cube Ψ)} → Shaped Ψ r → Shaped Ψ s → Shaped Ψ (r ∩ s)

-- What has to be known about the faces of cubes. Files that use it do not have to import how it is shown.
record Decisions : Set where
  field
    decide : ∀ Ψ (r : Int (cube Ψ)) → Reached? r
    which : ∀ Ψ (r s : Int (cube Ψ)) → r ∪ s ≡ finish → Which r s
    shaped : ∀ Ψ (r : Int (cube Ψ)) → Shaped Ψ r
    ends-apart : ∀ Ψ → start {cube Ψ} ≡ finish → ⊥ᵖ
    same-on-face : ∀ Ψ (r : Int (cube Ψ)) {A : Ty (cube Ψ ▷F r) i} (t u : Tm (cube Ψ ▷F r) A) →
      (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → t [ γ ,F f ] refl ≡ u [ γ ,F f ] refl) → t ≡ u
