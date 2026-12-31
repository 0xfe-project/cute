module Cubes.Recursion where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open import Cubes.Base

-- The numbers over a cube that are equal to a numeral
data Number (Ψ : Cube) : Tm (cube Ψ) ℕ → Set where
  ze-number : Number Ψ (ze refl)
  su-number : {n : Tm (cube Ψ) ℕ} → Number Ψ n → Number Ψ (su n refl)

number-shift : ∀ {Ψ n} → Number Ψ n → ∀ Φ (ρ : Φ ⇒ Ψ) → Number Φ (n [ ρ ] refl)
number-shift ze-number Φ ρ = ze-number
number-shift (su-number n) Φ ρ = su-number (number-shift n Φ ρ)

number-id : ∀ {Ψ n} (nᴹ : Number Ψ n) → number-shift nᴹ Ψ id ≡ nᴹ
number-id ze-number = refl
number-id (su-number n) = cong su-number (number-id n)

number-∘ : ∀ {Ψ n} (nᴹ : Number Ψ n) Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → number-shift (number-shift nᴹ Φ ρ) Φ' ρ' ≡ number-shift nᴹ Φ' (ρ ∘ ρ')
number-∘ ze-number Φ ρ Φ' ρ' = refl
number-∘ (su-number n) Φ ρ Φ' ρ' = cong su-number (number-∘ n Φ ρ Φ' ρ')

Numbers-over : (Ψ : Cube) → Local Ψ zero ℕ
Numbers-over Ψ = local (λ Φ _ → Number Φ) (λ _ _ _ n → number-shift n) (λ _ _ _ n → number-id n) (λ _ _ _ n → number-∘ n)

good-ze : ∀ {Ψ} → Good (Numbers-over Ψ) (ze refl)
good-ze = good (λ _ _ → ze-number) (λ _ _ _ _ → refl)

good-su : ∀ {Ψ n} → Good (Numbers-over Ψ) n → Good (Numbers-over Ψ) (su n refl)
good-su g = good (λ Φ ρ → su-number (val g Φ ρ)) (λ Φ ρ Φ' ρ' → cong su-number (val-shift g Φ ρ Φ' ρ'))

-- Recursion over a cube. What a result is does not matter here, only how results are shifted.
-- Results are asked about numbers together with everything they become.
module Recursion {ℓ} {Ψ : Cube} (R : ∀ Φ (ρ : Φ ⇒ Ψ) n → Good (Numbers-over Φ) n → Set ℓ)
  (S : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) → R Φ ρ n g → ∀ Φ' (ρ' : Φ' ⇒ Φ) → R Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ'))
  (S-∘ : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) r Φ' (ρ' : Φ' ⇒ Φ) Φ'' (ρ'' : Φ'' ⇒ Φ') →
    S Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (S Φ ρ n g r Φ' ρ') Φ'' ρ'' ≡ S Φ ρ n g r Φ'' (ρ' ∘ ρ'')) where

  record Results Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) : Set ℓ where
    constructor results
    field
      res : ∀ Φ' (ρ' : Φ' ⇒ Φ) → R Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ')
      res-shift : ∀ Φ' (ρ' : Φ' ⇒ Φ) Φ'' (ρ'' : Φ'' ⇒ Φ') → S Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (res Φ' ρ') Φ'' ρ'' ≡ res Φ'' (ρ' ∘ ρ'')
  open Results public

  results-equal : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n g} (h k : Results Φ ρ n g) → (∀ Φ' ρ' → res h Φ' ρ' ≡ res k Φ' ρ') → h ≡ k
  results-equal {Φ} {ρ} {n} {g} h k e = build (pointwise λ Φ' → pointwise λ ρ' → e Φ' ρ') (res-shift h) (res-shift k)
    where
    build : {a b : ∀ Φ' (ρ' : Φ' ⇒ Φ) → R Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ')} → a ≡ b → ∀ c d → _≡_ {A = Results Φ ρ n g} (results a c) (results b d)
    build refl c d = refl

  all : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n g} → R Φ ρ n g → Results Φ ρ n g
  res (all {Φ} {ρ} {n} {g} r) = S Φ ρ n g r
  res-shift (all {Φ} {ρ} {n} {g} r) = S-∘ Φ ρ n g r

  later : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n g} → Results Φ ρ n g → ∀ {Φ'} (ρ' : Φ' ⇒ Φ) → Results Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ')
  res (later h ρ') Φ'' ρ'' = res h Φ'' (ρ' ∘ ρ'')
  res-shift (later h ρ') Φ'' ρ'' = res-shift h Φ'' (ρ' ∘ ρ'')

  module Steps (zᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) → R Φ ρ (ze refl) good-ze)
    (z-shift : ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → S Φ ρ (ze refl) good-ze (zᴹ Φ ρ) Φ' ρ' ≡ zᴹ Φ' (ρ ∘ ρ'))
    (sᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) n g → Results Φ ρ n g → R Φ ρ (su n refl) (good-su g))
    (s-shift : ∀ Φ (ρ : Φ ⇒ Ψ) n g (h : Results Φ ρ n g) Φ' (ρ' : Φ' ⇒ Φ) →
      S Φ ρ (su n refl) (good-su g) (sᴹ Φ ρ n g h) Φ' ρ' ≡ sᴹ Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (later h ρ')) where

    recursion : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (nᴹ : Number Φ n) → R Φ ρ n (spread (Numbers-over Φ) nᴹ)
    recursion Φ ρ ze-number = zᴹ Φ ρ
    recursion Φ ρ (su-number {n} nᴹ) = sᴹ Φ ρ n (spread (Numbers-over Φ) nᴹ) (all (recursion Φ ρ nᴹ))

    along-number : ∀ Φ (ρ : Φ ⇒ Ψ) {n} {g h : Good (Numbers-over Φ) n} → g ≡ h → R Φ ρ n g → R Φ ρ n h
    along-number Φ ρ {n} e r = carry₀ (λ h _ → R Φ ρ n h) r e

    recurse : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) → R Φ ρ n g
    recurse Φ ρ g = along-number Φ ρ (spread-val g) (recursion Φ ρ (val g Φ id))

    step-along : ∀ Φ (ρ : Φ ⇒ Ψ) {n} {g h : Good (Numbers-over Φ) n} (e : g ≡ h) (r : R Φ ρ n g) →
      along-number Φ ρ (cong good-su e) (sᴹ Φ ρ n g (all r)) ≡ sᴹ Φ ρ n h (all (along-number Φ ρ e r))
    step-along Φ ρ refl r = refl

    recursion-shift : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (nᴹ : Number Φ n) Φ' (ρ' : Φ' ⇒ Φ) →
      S Φ ρ n (spread (Numbers-over Φ) nᴹ) (recursion Φ ρ nᴹ) Φ' ρ' ≡ recurse Φ' (ρ ∘ ρ') (spread (Numbers-over Φ) nᴹ ∣ᵍ ρ')
    recursion-shift Φ ρ ze-number Φ' ρ' = z-shift Φ ρ Φ' ρ'
    recursion-shift Φ ρ (su-number {n} nᴹ) Φ' ρ' =
      trans (s-shift Φ ρ n g (all (recursion Φ ρ nᴹ)) Φ' ρ')
      (trans (cong (sᴹ Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ'))
        (results-equal _ _ λ Φ'' ρ'' → trans (sym (S-∘ Φ ρ n g (recursion Φ ρ nᴹ) Φ' ρ' Φ'' ρ''))
          (cong (λ r → S Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') r Φ'' ρ'') (recursion-shift Φ ρ nᴹ Φ' ρ'))))
        (sym (step-along Φ' (ρ ∘ ρ') (spread-val (g ∣ᵍ ρ')) (recursion Φ' (ρ ∘ ρ') (number-shift nᴹ Φ' ρ')))))
      where
      g = spread (Numbers-over Φ) nᴹ

    along-shift : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (nᴹ : Number Φ n) {g : Good (Numbers-over Φ) n} (e : spread (Numbers-over Φ) nᴹ ≡ g) Φ' (ρ' : Φ' ⇒ Φ) →
      S Φ ρ n g (along-number Φ ρ e (recursion Φ ρ nᴹ)) Φ' ρ' ≡ recurse Φ' (ρ ∘ ρ') (g ∣ᵍ ρ')
    along-shift Φ ρ nᴹ refl Φ' ρ' = recursion-shift Φ ρ nᴹ Φ' ρ'

    recurse-shift : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) Φ' (ρ' : Φ' ⇒ Φ) →
      S Φ ρ n g (recurse Φ ρ g) Φ' ρ' ≡ recurse Φ' (ρ ∘ ρ') (g ∣ᵍ ρ')
    recurse-shift Φ ρ g = along-shift Φ ρ (val g Φ id) (spread-val g)

    all-recurse : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) → Results Φ ρ n g
    res (all-recurse Φ ρ g) Φ' ρ' = recurse Φ' (ρ ∘ ρ') (g ∣ᵍ ρ')
    res-shift (all-recurse Φ ρ g) Φ' ρ' = recurse-shift Φ' (ρ ∘ ρ') (g ∣ᵍ ρ')

    recurse-su : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) → recurse Φ ρ (good-su g) ≡ sᴹ Φ ρ n g (all-recurse Φ ρ g)
    recurse-su Φ ρ {n} g = trans (step-along Φ ρ (spread-val g) (recursion Φ ρ (val g Φ id)))
      (cong (sᴹ Φ ρ n g) (results-equal _ _ (recurse-shift Φ ρ g)))

-- Starting from a replaced cube gives the same results.
module Later {ℓ} {Ψ : Cube} (R : ∀ Φ (ρ : Φ ⇒ Ψ) n → Good (Numbers-over Φ) n → Set ℓ)
  (S : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) → R Φ ρ n g → ∀ Φ' (ρ' : Φ' ⇒ Φ) → R Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ'))
  (S-∘ : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) r Φ' (ρ' : Φ' ⇒ Φ) Φ'' (ρ'' : Φ'' ⇒ Φ') →
    S Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (S Φ ρ n g r Φ' ρ') Φ'' ρ'' ≡ S Φ ρ n g r Φ'' (ρ' ∘ ρ''))
  (open Recursion R S S-∘)
  (zᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) → R Φ ρ (ze refl) good-ze)
  (z-shift : ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → S Φ ρ (ze refl) good-ze (zᴹ Φ ρ) Φ' ρ' ≡ zᴹ Φ' (ρ ∘ ρ'))
  (sᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) n g → Results Φ ρ n g → R Φ ρ (su n refl) (good-su g))
  (s-shift : ∀ Φ (ρ : Φ ⇒ Ψ) n g (h : Results Φ ρ n g) Φ' (ρ' : Φ' ⇒ Φ) →
    S Φ ρ (su n refl) (good-su g) (sᴹ Φ ρ n g h) Φ' ρ' ≡ sᴹ Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (later h ρ'))
  {Φ₀ : Cube} (ρ₀ : Φ₀ ⇒ Ψ) where

  open Steps zᴹ z-shift sᴹ s-shift
  module There = Recursion (λ Φ ρ → R Φ (ρ₀ ∘ ρ)) (λ Φ ρ → S Φ (ρ₀ ∘ ρ)) (λ Φ ρ → S-∘ Φ (ρ₀ ∘ ρ))
  module ThereSteps = There.Steps (λ Φ ρ → zᴹ Φ (ρ₀ ∘ ρ)) (λ Φ ρ → z-shift Φ (ρ₀ ∘ ρ))
    (λ Φ ρ n g h → sᴹ Φ (ρ₀ ∘ ρ) n g (results (There.res h) (There.res-shift h)))
    (λ Φ ρ n g h → s-shift Φ (ρ₀ ∘ ρ) n g (results (There.res h) (There.res-shift h)))

  same-recursion : ∀ Φ (ρ : Φ ⇒ Φ₀) {n} (nᴹ : Number Φ n) → recursion Φ (ρ₀ ∘ ρ) nᴹ ≡ ThereSteps.recursion Φ ρ nᴹ
  same-recursion Φ ρ ze-number = refl
  same-recursion Φ ρ (su-number {n} nᴹ) = cong (λ r → sᴹ Φ (ρ₀ ∘ ρ) n (spread (Numbers-over Φ) nᴹ) (all r)) (same-recursion Φ ρ nᴹ)

  same-results : ∀ Φ (ρ : Φ ⇒ Φ₀) {n} (g : Good (Numbers-over Φ) n) → recurse Φ (ρ₀ ∘ ρ) g ≡ ThereSteps.recurse Φ ρ g
  same-results Φ ρ g = cong (along-number Φ (ρ₀ ∘ ρ) (spread-val g)) (same-recursion Φ ρ (val g Φ id))
