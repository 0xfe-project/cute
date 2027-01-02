module Cubes.Cube (Variables : Prop) where

open import Equality
open import Syntax.Contexts

-- The contexts that contain places and, if they may be open, also variables. They do not contain faces.
infixl 5 _&_[_]
data Cube : Set
cube : Cube → Con

data Cube where
  ∙ : Cube
  _+ : Cube → Cube
  _&_[_] : (Ψ : Cube) → Ty (cube Ψ) i → Variables → Cube

cube ∙ = ◇
cube (Ψ +) = cube Ψ ▷I
cube (Ψ & A [ o ]) = cube Ψ ▷ A

infix 4 _⇒_
_⇒_ : Cube → Cube → Set
Φ ⇒ Ψ = Sub (cube Φ) (cube Ψ)
