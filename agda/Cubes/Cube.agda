module Cubes.Cube where

open import Syntax.Contexts

-- The contexts that contain nothing but places
data Cube : Set where
  ∙ : Cube
  _+ : Cube → Cube

cube : Cube → Con
cube ∙ = ◇
cube (Ψ +) = cube Ψ ▷I

infix 4 _⇒_
_⇒_ : Cube → Cube → Set
Φ ⇒ Ψ = Sub (cube Φ) (cube Ψ)
