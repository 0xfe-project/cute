module Syntax.FunctionTransport where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
open import Terms.CarriedFunctions

-- Carrying a function is carrying its argument back and its result forth.
postulate
  transp-Π : (F : Family (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Π (dom F) (cod F)) r) (c₂ : Unchanging₂ F r) (t : Tm Γ (Π (dom F) (cod F) [ ⟨ start ⟩I ]T)) →
    transp (Π (dom F) (cod F)) r c t refl ≡ Carry-function.carried F r c₂ t
