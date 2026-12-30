module Canonical where

open import Equality
open import Syntax
open import Closed using (closed-model)
open import Closed.Base using (value; tt)
open import Closed.Numbers using (Number; ze-number; su-number)
open import Closed.Universes using (Raised)
open Raised
open import Induction
open Hold closed-model using (every-tm)

numeral : Nat → Tm Γ ℕ
numeral zero = ze refl
numeral (suc n) = su (numeral n) refl

record Canonical (t : Tm ◇ ℕ) : Set where
  constructor _,_
  field
    number : Nat
    equal : t ≡ numeral number

read : {t : Tm ◇ ℕ} → Number t → Canonical t
read ze-number = zero , refl
read (su-number n) with read n
... | m , e = suc m , cong (λ t → su t refl) e

-- Every closed number is equal to a numeral.
canonical : (t : Tm ◇ ℕ) → Canonical t
canonical t = read (value (every-tm t) id tt)

data ⊥ : Set where

-- The type of terms that every type has
Everything : Ty Γ (suc zero)
Everything = Π (U zero) (Up (El (q refl)))

-- No closed term is an element of every type.
consistent : Tm ◇ Everything → ⊥
consistent t = unraised (value (every-tm t) id tt (code ℕ refl) λ _ → ⊥)

-- A type that has elements at zero and none at the other numbers
only-zero : Tm Γ ℕ → Ty Γ (suc zero)
only-zero n = El (rec (U (suc zero)) (code (Up ℕ) refl) (code Everything refl) n refl)

zero-is-not-one : ze {◇} refl ≡ su (ze refl) refl → ⊥
zero-is-not-one e = consistent (raise (ze refl) refl [ id ] sym (cong only-zero e))
