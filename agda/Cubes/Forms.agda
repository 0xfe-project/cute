module Cubes.Forms where

open import Equality
open import Syntax.Contexts
open import Syntax.Places

-- How a type is built, with the parts it is built from.
-- Of a glued type whose face is not reached, nothing more is said than that it is one,
-- and the same for a type that is known only on a face.
data Form (Γ : Con) : Nat → Set where
  functions pairs : (A : Ty Γ i) → Ty (Γ ▷ A) i → Form Γ i
  paths : (A : Ty (Γ ▷I) i) → Tm Γ (A [ ⟨ start ⟩I ]T) → Tm Γ (A [ ⟨ finish ⟩I ]T) → Form Γ i
  sums : Ty Γ i → Ty Γ i → Form Γ i
  numbers empty unit : Form Γ zero
  universe : Form Γ (suc i)
  raised : Ty Γ i → Form Γ (suc i)
  marked : Nat → Ty Γ i → Form Γ i
  glued unknown : Form Γ i
