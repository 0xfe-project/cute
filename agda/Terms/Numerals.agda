module Terms.Numerals where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers

numeral : Nat → Tm Γ ℕ
numeral zero = ze refl
numeral (suc n) = su (numeral n) refl

numeral-kept : (n : Nat) (σ : Sub Δ Γ) → numeral n [ σ ] refl ≡ numeral n
numeral-kept zero σ = refl
numeral-kept (suc n) σ = cong (λ t → su t refl) (numeral-kept n σ)
