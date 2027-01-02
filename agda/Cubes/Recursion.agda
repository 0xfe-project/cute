module Cubes.Recursion (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open import Cubes.Base Variables
open import Cubes.Decisions Variables using (⊥ᵖ)
open import Cubes.Impossible Variables
open import Cubes.Regions Variables

-- The numbers over a cube that are equal to a numeral. If there are variables, nothing may be known about a number yet,
-- except in a region where it has a value.
data Number : (Ψ : Cube) → Tm (cube Ψ) ℕ → Set
number-shift : ∀ {Ψ n} → Number Ψ n → ∀ Φ (ρ : Φ ⇒ Ψ) → Number Φ (n [ ρ ] refl)

Values-on : ∀ {Ψ} → Tm (cube Ψ) ℕ → Region Ψ → Set
Values-on {Ψ} n K = ∀ Φ (ρ : Φ ⇒ Ψ) → covers K Φ ρ ≡ true → Number Φ (n [ ρ ] refl)

Natural-on : ∀ {Ψ} (n : Tm (cube Ψ) ℕ) (K : Region Ψ) → Values-on n K → Prop
Natural-on {Ψ} n K values = ∀ Φ (ρ : Φ ⇒ Ψ) f Φ' (δ : Φ' ⇒ Φ) → number-shift (values Φ ρ f) Φ' δ ≡ values Φ' (ρ ∘ δ) (covers-stays K Φ ρ f Φ' δ)

data Number where
  ze-number : ∀ {Ψ} → Number Ψ (ze refl)
  su-number : ∀ {Ψ} {n : Tm (cube Ψ) ℕ} → Number Ψ n → Number Ψ (su n refl)
  unknown-number : ∀ {Ψ} {n : Tm (cube Ψ) ℕ} → Variables → (K : Region Ψ) → (covers K Ψ id ≡ true → ⊥ᵖ) → (values : ∀ Φ (ρ : Φ ⇒ Ψ) → covers K Φ ρ ≡ true → Number Φ (n [ ρ ] refl)) →
    (∀ Φ (ρ : Φ ⇒ Ψ) f Φ' (δ : Φ' ⇒ Φ) → number-shift (values Φ ρ f) Φ' δ ≡ values Φ' (ρ ∘ δ) (covers-stays K Φ ρ f Φ' δ)) → Number Ψ n

-- The value in the region, or that nothing is known
in-region-or : ∀ {Ψ} (n : Tm (cube Ψ) ℕ) (K : Region Ψ) (v : (covers K Ψ id ≡ true → ⊥ᵖ) → Variables) (values : Values-on n K) → Natural-on n K values → Whether (covers K Ψ id) → Number Ψ n

number-shift ze-number Φ ρ = ze-number
number-shift (su-number n) Φ ρ = su-number (number-shift n Φ ρ)
number-shift {n = n} (unknown-number v K no values natural) Φ ρ =
  in-region-or (n [ ρ ] refl) (K ∣ʳ ρ) (λ _ → v) (λ Φ' ρ' → values Φ' (ρ ∘ ρ')) (λ Φ' ρ' → natural Φ' (ρ ∘ ρ')) (whether (covers K Φ ρ))

in-region-or {Ψ} n K v values natural (it-is f) = values Ψ id f
in-region-or n K v values natural (it-is-not no) = unknown-number (v no) K no values natural

in-region-shift : ∀ {Ψ} (n : Tm (cube Ψ) ℕ) (K : Region Ψ) v (values : Values-on n K) natural (d : Whether (covers K Ψ id)) Φ (ρ : Φ ⇒ Ψ) v' (d' : Whether (covers K Φ ρ)) →
  number-shift (in-region-or n K v values natural d) Φ ρ ≡ in-region-or (n [ ρ ] refl) (K ∣ʳ ρ) v' (λ Φ' ρ' → values Φ' (ρ ∘ ρ')) (λ Φ' ρ' → natural Φ' (ρ ∘ ρ')) d'
in-region-shift {Ψ} n K v values natural (it-is f) Φ ρ v' (it-is f') = natural Ψ id f Φ ρ
in-region-shift {Ψ} n K v values natural (it-is f) Φ ρ v' (it-is-not no) = nothing-equal (no (covers-stays K Ψ id f Φ ρ))
in-region-shift {Ψ} n K v values natural (it-is-not no) Φ ρ v' d' = any-decision (whether (covers K Φ ρ)) d'
  where
  any-decision : (d d' : Whether (covers K Φ ρ)) → in-region-or (n [ ρ ] refl) (K ∣ʳ ρ) (λ _ → v no) (λ Φ' ρ' → values Φ' (ρ ∘ ρ')) (λ Φ' ρ' → natural Φ' (ρ ∘ ρ')) d ≡ in-region-or (n [ ρ ] refl) (K ∣ʳ ρ) v' (λ Φ' ρ' → values Φ' (ρ ∘ ρ')) (λ Φ' ρ' → natural Φ' (ρ ∘ ρ')) d'
  any-decision (it-is f) (it-is f') = refl
  any-decision (it-is f) (it-is-not no) = nothing-equal (no f)
  any-decision (it-is-not no) (it-is f) = nothing-equal (no f)
  any-decision (it-is-not no) (it-is-not no') = refl

in-region-reached : ∀ {Ψ} (n : Tm (cube Ψ) ℕ) (K : Region Ψ) v (values : Values-on n K) natural (d : Whether (covers K Ψ id)) (f : covers K Ψ id ≡ true) → in-region-or n K v values natural d ≡ values Ψ id f
in-region-reached n K v values natural (it-is f') f = refl
in-region-reached n K v values natural (it-is-not no) f = nothing-equal (no f)

number-id : ∀ {Ψ n} (nᴹ : Number Ψ n) → number-shift nᴹ Ψ id ≡ nᴹ
number-id ze-number = refl
number-id (su-number n) = cong su-number (number-id n)
number-id {Ψ} {n} (unknown-number v K no values natural) = still-unknown (whether (covers K Ψ id))
  where
  still-unknown : (d : Whether (covers K Ψ id)) → in-region-or n K (λ _ → v) values natural d ≡ unknown-number v K no values natural
  still-unknown (it-is f) = nothing-equal (no f)
  still-unknown (it-is-not _) = refl

number-∘ : ∀ {Ψ n} (nᴹ : Number Ψ n) Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → number-shift (number-shift nᴹ Φ ρ) Φ' ρ' ≡ number-shift nᴹ Φ' (ρ ∘ ρ')
number-∘ ze-number Φ ρ Φ' ρ' = refl
number-∘ (su-number n) Φ ρ Φ' ρ' = cong su-number (number-∘ n Φ ρ Φ' ρ')
number-∘ {n = n} (unknown-number v K no values natural) Φ ρ Φ' ρ' =
  in-region-shift (n [ ρ ] refl) (K ∣ʳ ρ) (λ _ → v) (λ Φ' ρ' → values Φ' (ρ ∘ ρ')) (λ Φ' ρ' → natural Φ' (ρ ∘ ρ')) (whether (covers K Φ ρ)) Φ' ρ' (λ _ → v) (whether (covers K Φ' (ρ ∘ ρ')))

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

  -- Values of a result in a region, and that they belong together
  Results-on : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) → Region Φ → Set ℓ
  Results-on Φ ρ n g K = ∀ Φ' (ρ' : Φ' ⇒ Φ) → covers K Φ' ρ' ≡ true → R Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ')

  Belong : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) (K : Region Φ) → Results-on Φ ρ n g K → Prop
  Belong Φ ρ n g K m = ∀ Φ' (ρ' : Φ' ⇒ Φ) f Φ'' (ρ'' : Φ'' ⇒ Φ') → S Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (m Φ' ρ' f) Φ'' ρ'' ≡ m Φ'' (ρ' ∘ ρ'') (covers-stays K Φ' ρ' f Φ'' ρ'')

  -- A result for a number about which nothing is known. Where its value is known, it has to be the result there.
  record Completing : Set (lsuc ℓ) where
    field
      completed : Variables → ∀ Φ (ρ : Φ ⇒ Ψ) n g (K : Region Φ) (m : Results-on Φ ρ n g K) → Belong Φ ρ n g K m → R Φ ρ n g
      completed-shift : ∀ v Φ (ρ : Φ ⇒ Ψ) n g K m b Φ' (ρ' : Φ' ⇒ Φ) →
        S Φ ρ n g (completed v Φ ρ n g K m b) Φ' ρ' ≡ completed v Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (K ∣ʳ ρ') (λ Φ'' ρ'' → m Φ'' (ρ' ∘ ρ'')) (λ Φ'' ρ'' → b Φ'' (ρ' ∘ ρ''))
      completed-reached : ∀ v Φ (ρ : Φ ⇒ Ψ) n g K m b (f : covers K Φ id ≡ true) → completed v Φ ρ n g K m b ≡ m Φ id f
  open Completing public

  module Steps (zᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) → R Φ ρ (ze refl) good-ze)
    (z-shift : ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → S Φ ρ (ze refl) good-ze (zᴹ Φ ρ) Φ' ρ' ≡ zᴹ Φ' (ρ ∘ ρ'))
    (sᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) n g → Results Φ ρ n g → R Φ ρ (su n refl) (good-su g))
    (s-shift : ∀ Φ (ρ : Φ ⇒ Ψ) n g (h : Results Φ ρ n g) Φ' (ρ' : Φ' ⇒ Φ) →
      S Φ ρ (su n refl) (good-su g) (sᴹ Φ ρ n g h) Φ' ρ' ≡ sᴹ Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (later h ρ'))
    (C : Completing) where

    -- What the result at a number is
    data At-ze Φ (ρ : Φ ⇒ Ψ) : ∀ n g → R Φ ρ n g → Prop ℓ where
      at-ze : At-ze Φ ρ (ze refl) good-ze (zᴹ Φ ρ)

    data At-su Φ (ρ : Φ ⇒ Ψ) n g (Q : R Φ ρ n g → Prop ℓ) : ∀ n' g' → R Φ ρ n' g' → Prop ℓ where
      at-su : ∀ r → Q r → At-su Φ ρ n g Q (su n refl) (good-su g) (sᴹ Φ ρ n g (all r))

    data At-unknown Φ (ρ : Φ ⇒ Ψ) n g (K : Region Φ) (Q : ∀ Φ' (ρ' : Φ' ⇒ Φ) → covers K Φ' ρ' ≡ true → R Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') → Prop ℓ) : R Φ ρ n g → Prop ℓ where
      at-unknown : ∀ v m b → (∀ Φ' ρ' f → Q Φ' ρ' f (m Φ' ρ' f)) → At-unknown Φ ρ n g K Q (completed C v Φ ρ n g K m b)

    Is : ∀ Φ (ρ : Φ ⇒ Ψ) {n} → Number Φ n → ∀ g → R Φ ρ n g → Prop ℓ
    Is Φ ρ {n} ze-number g r = At-ze Φ ρ n g r
    Is Φ ρ {n'} (su-number {n = n} nᴹ) g r = At-su Φ ρ n (spread (Numbers-over Φ) nᴹ) (Is Φ ρ nᴹ (spread (Numbers-over Φ) nᴹ)) n' g r
    Is Φ ρ {n} (unknown-number v K no values natural) g r = At-unknown Φ ρ n g K (λ Φ' ρ' f → Is Φ' (ρ ∘ ρ') (values Φ' ρ' f) (g ∣ᵍ ρ')) r

    same-on : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n g K} {m m' : Results-on Φ ρ n g K} → (∀ Φ' ρ' f → m Φ' ρ' f ≡ m' Φ' ρ' f) → m ≡ m'
    same-on e = pointwise λ Φ' → pointwise λ ρ' → on-proofs λ f → e Φ' ρ' f

    -- There is only one result.
    only-one : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (nᴹ : Number Φ n) g {r r'} → Is Φ ρ nᴹ g r → Is Φ ρ nᴹ g r' → r ≡ r'
    only-one Φ ρ ze-number g at-ze at-ze = refl
    only-one Φ ρ (su-number {n = n} nᴹ) g (at-su r q) (at-su r' q') = cong (λ r → sᴹ Φ ρ n (spread (Numbers-over Φ) nᴹ) (all r)) (only-one Φ ρ nᴹ _ q q')
    only-one Φ ρ {n} (unknown-number _ K no values natural) g (at-unknown v m b q) (at-unknown v' m' b' q') =
      same-completed (same-on {Φ} {ρ} {n} {g} {K} λ Φ' ρ' f → only-one Φ' (ρ ∘ ρ') (values Φ' ρ' f) (g ∣ᵍ ρ') (q Φ' ρ' f) (q' Φ' ρ' f))
      where
      same-completed : ∀ {m m' b b'} → m ≡ m' → completed C v Φ ρ n g K m b ≡ completed C v Φ ρ n g K m' b'
      same-completed refl = refl

    is-same : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n} {nᴹ mᴹ : Number Φ n} {g r r'} → nᴹ ≡ mᴹ → r ≡ r' → Is Φ ρ nᴹ g r → Is Φ ρ mᴹ g r'
    is-same refl refl q = q

    is-su : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n} (nᴹ : Number Φ n) {g r} → spread (Numbers-over Φ) nᴹ ≡ g → Is Φ ρ nᴹ g r → Is Φ ρ (su-number nᴹ) (good-su g) (sᴹ Φ ρ n g (all r))
    is-su nᴹ refl q = at-su _ q

    all-later : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n g} (r : R Φ ρ n g) Φ' (ρ' : Φ' ⇒ Φ) → all (S Φ ρ n g r Φ' ρ') ≡ later (all r) ρ'
    all-later {Φ} {ρ} {n} {g} r Φ' ρ' = results-equal _ _ λ Φ'' ρ'' → S-∘ Φ ρ n g r Φ' ρ' Φ'' ρ''

    -- The result at a number becomes the result at what the number becomes.
    is-shifted : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (nᴹ : Number Φ n) g {r} → Is Φ ρ nᴹ g r → ∀ Φ' (ρ' : Φ' ⇒ Φ) → Is Φ' (ρ ∘ ρ') (number-shift nᴹ Φ' ρ') (g ∣ᵍ ρ') (S Φ ρ n g r Φ' ρ')
    is-shifted Φ ρ ze-number g at-ze Φ' ρ' = is-same refl (sym (z-shift Φ ρ Φ' ρ')) at-ze
    is-shifted Φ ρ (su-number {n = n} nᴹ) g (at-su r q) Φ' ρ' = is-same refl
      (trans (cong (sᴹ Φ' (ρ ∘ ρ') (n [ ρ' ] refl) _) (all-later r Φ' ρ')) (sym (s-shift Φ ρ n _ (all r) Φ' ρ')))
      (is-su (number-shift nᴹ Φ' ρ') (spread-val (spread (Numbers-over Φ) nᴹ ∣ᵍ ρ')) (is-shifted Φ ρ nᴹ _ q Φ' ρ'))
    is-shifted Φ ρ {n} (unknown-number _ K no values natural) g (at-unknown v m b q) Φ' ρ' = by (whether (covers K Φ' ρ'))
      where
      there = completed C v Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (K ∣ʳ ρ') (λ Φ'' ρ'' → m Φ'' (ρ' ∘ ρ'')) (λ Φ'' ρ'' → b Φ'' (ρ' ∘ ρ''))
      moved : there ≡ S Φ ρ n g (completed C v Φ ρ n g K m b) Φ' ρ'
      moved = sym (completed-shift C v Φ ρ n g K m b Φ' ρ')
      by : (d : Whether (covers K Φ' ρ')) → Is Φ' (ρ ∘ ρ') (in-region-or (n [ ρ' ] refl) (K ∣ʳ ρ') (λ _ → v) (λ Φ'' ρ'' → values Φ'' (ρ' ∘ ρ'')) (λ Φ'' ρ'' → natural Φ'' (ρ' ∘ ρ'')) d) (g ∣ᵍ ρ') (S Φ ρ n g (completed C v Φ ρ n g K m b) Φ' ρ')
      by (it-is f) = is-same refl (trans (sym (completed-reached C v Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (K ∣ʳ ρ') _ _ f)) moved) (q Φ' ρ' f)
      by (it-is-not no') = is-same {nᴹ = unknown-number v (K ∣ʳ ρ') no' (λ Φ'' ρ'' → values Φ'' (ρ' ∘ ρ'')) (λ Φ'' ρ'' → natural Φ'' (ρ' ∘ ρ''))} {g = g ∣ᵍ ρ'} refl moved (at-unknown {K = K ∣ʳ ρ'} {λ Φ'' ρ'' f → Is Φ'' (ρ ∘ ρ' ∘ ρ'') (values Φ'' (ρ' ∘ ρ'') f) (g ∣ᵍ (ρ' ∘ ρ''))} v (λ Φ'' ρ'' → m Φ'' (ρ' ∘ ρ'')) (λ Φ'' ρ'' → b Φ'' (ρ' ∘ ρ'')) (λ Φ'' ρ'' f → q Φ'' (ρ' ∘ ρ'') f))

    record Found Φ (ρ : Φ ⇒ Ψ) {n} (nᴹ : Number Φ n) g : Set ℓ where
      constructor found
      field
        result : R Φ ρ n g
        result-is : Is Φ ρ nᴹ g result
    open Found

    found-at : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n} {nᴹ : Number Φ n} {g h} → g ≡ h → Found Φ ρ nᴹ g → Found Φ ρ nᴹ h
    found-at {Φ} {ρ} {n} {nᴹ} e (found r q) = found (carry₀ (λ h _ → R Φ ρ n h) r e) (carried e)
      where
      carried : ∀ {h} (e : _ ≡ h) → Is Φ ρ nᴹ h (carry₀ (λ h _ → R Φ ρ n h) r e)
      carried refl = q

    -- Every number has a result.
    recursion : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (nᴹ : Number Φ n) → Found Φ ρ nᴹ (spread (Numbers-over Φ) nᴹ)
    recursion Φ ρ ze-number = found (zᴹ Φ ρ) at-ze
    recursion Φ ρ (su-number {n = n} nᴹ) = found (sᴹ Φ ρ n (spread (Numbers-over Φ) nᴹ) (all (result (recursion Φ ρ nᴹ)))) (at-su _ (result-is (recursion Φ ρ nᴹ)))
    recursion Φ ρ {n} (unknown-number v K no values natural) = found (completed C v Φ ρ n g K (λ Φ' ρ' f → result (found-there Φ' ρ' f)) belong) (at-unknown v _ belong λ Φ' ρ' f → result-is (found-there Φ' ρ' f))
      where
      g = spread (Numbers-over Φ) (unknown-number v K no values natural)
      becomes : ∀ Φ' (ρ' : Φ' ⇒ Φ) (f : covers K Φ' ρ' ≡ true) → spread (Numbers-over Φ') (values Φ' ρ' f) ≡ g ∣ᵍ ρ'
      becomes Φ' ρ' f = trans (cong (spread (Numbers-over Φ')) (sym (in-region-reached (n [ ρ' ] refl) (K ∣ʳ ρ') (λ _ → v) _ (λ Φ'' ρ'' → natural Φ'' (ρ' ∘ ρ'')) (whether (covers K Φ' ρ')) f))) (spread-val (g ∣ᵍ ρ'))
      found-there : ∀ Φ' (ρ' : Φ' ⇒ Φ) (f : covers K Φ' ρ' ≡ true) → Found Φ' (ρ ∘ ρ') (values Φ' ρ' f) (g ∣ᵍ ρ')
      found-there Φ' ρ' f = found-at (becomes Φ' ρ' f) (recursion Φ' (ρ ∘ ρ') (values Φ' ρ' f))
      belong : Belong Φ ρ n g K (λ Φ' ρ' f → result (found-there Φ' ρ' f))
      belong Φ' ρ' f Φ'' ρ'' = only-one Φ'' (ρ ∘ ρ' ∘ ρ'') (values Φ'' (ρ' ∘ ρ'') f') (g ∣ᵍ (ρ' ∘ ρ''))
          (is-same (natural Φ' ρ' f Φ'' ρ'') refl (is-shifted Φ' (ρ ∘ ρ') (values Φ' ρ' f) (g ∣ᵍ ρ') (result-is (found-there Φ' ρ' f)) Φ'' ρ'')) (result-is (found-there Φ'' (ρ' ∘ ρ'') f'))
        where
        f' = covers-stays K Φ' ρ' f Φ'' ρ''

    recursed : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) → Found Φ ρ (val g Φ id) g
    recursed Φ ρ g = found-at (spread-val g) (recursion Φ ρ (val g Φ id))

    recurse : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) → R Φ ρ n g
    recurse Φ ρ g = result (recursed Φ ρ g)

    recurse-is : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) → Is Φ ρ (val g Φ id) g (recurse Φ ρ g)
    recurse-is Φ ρ g = result-is (recursed Φ ρ g)

    recurse-shift : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) Φ' (ρ' : Φ' ⇒ Φ) →
      S Φ ρ n g (recurse Φ ρ g) Φ' ρ' ≡ recurse Φ' (ρ ∘ ρ') (g ∣ᵍ ρ')
    recurse-shift Φ ρ g Φ' ρ' = only-one Φ' (ρ ∘ ρ') (val g Φ' ρ') (g ∣ᵍ ρ') (is-same (val-shift g Φ id Φ' ρ') refl (is-shifted Φ ρ (val g Φ id) g (recurse-is Φ ρ g) Φ' ρ')) (recurse-is Φ' (ρ ∘ ρ') (g ∣ᵍ ρ'))

    all-recurse : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) → Results Φ ρ n g
    res (all-recurse Φ ρ g) Φ' ρ' = recurse Φ' (ρ ∘ ρ') (g ∣ᵍ ρ')
    res-shift (all-recurse Φ ρ g) Φ' ρ' = recurse-shift Φ' (ρ ∘ ρ') (g ∣ᵍ ρ')

    recurse-ze : ∀ Φ (ρ : Φ ⇒ Ψ) → recurse Φ ρ good-ze ≡ zᴹ Φ ρ
    recurse-ze Φ ρ = only-one Φ ρ ze-number good-ze (recurse-is Φ ρ good-ze) at-ze

    recurse-su : ∀ Φ (ρ : Φ ⇒ Ψ) {n} (g : Good (Numbers-over Φ) n) → recurse Φ ρ (good-su g) ≡ sᴹ Φ ρ n g (all-recurse Φ ρ g)
    recurse-su Φ ρ {n} g = trans (only-one Φ ρ (su-number (val g Φ id)) (good-su g) (recurse-is Φ ρ (good-su g)) (is-su (val g Φ id) (spread-val g) (recurse-is Φ ρ g)))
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
  (C : Completing)
  {Φ₀ : Cube} (ρ₀ : Φ₀ ⇒ Ψ) where

  open Steps zᴹ z-shift sᴹ s-shift C
  module There = Recursion (λ Φ ρ → R Φ (ρ₀ ∘ ρ)) (λ Φ ρ → S Φ (ρ₀ ∘ ρ)) (λ Φ ρ → S-∘ Φ (ρ₀ ∘ ρ))
  module ThereSteps = There.Steps (λ Φ ρ → zᴹ Φ (ρ₀ ∘ ρ)) (λ Φ ρ → z-shift Φ (ρ₀ ∘ ρ))
    (λ Φ ρ n g h → sᴹ Φ (ρ₀ ∘ ρ) n g (results (There.res h) (There.res-shift h)))
    (λ Φ ρ n g h → s-shift Φ (ρ₀ ∘ ρ) n g (results (There.res h) (There.res-shift h)))
    (record { completed = λ v Φ ρ → completed C v Φ (ρ₀ ∘ ρ) ; completed-shift = λ v Φ ρ → completed-shift C v Φ (ρ₀ ∘ ρ) ; completed-reached = λ v Φ ρ → completed-reached C v Φ (ρ₀ ∘ ρ) })

  from-there : ∀ Φ (ρ : Φ ⇒ Φ₀) {n} (nᴹ : Number Φ n) g {r} → ThereSteps.Is Φ ρ nᴹ g r → Is Φ (ρ₀ ∘ ρ) nᴹ g r
  from-there Φ ρ ze-number g ThereSteps.at-ze = at-ze
  from-there Φ ρ (su-number nᴹ) g (ThereSteps.at-su r q) = at-su r (from-there Φ ρ nᴹ _ q)
  from-there Φ ρ (unknown-number _ K no values natural) g (ThereSteps.at-unknown v m b q) = at-unknown v m b λ Φ' ρ' f → from-there Φ' (ρ ∘ ρ') (values Φ' ρ' f) (g ∣ᵍ ρ') (q Φ' ρ' f)

  same-results : ∀ Φ (ρ : Φ ⇒ Φ₀) {n} (g : Good (Numbers-over Φ) n) → recurse Φ (ρ₀ ∘ ρ) g ≡ ThereSteps.recurse Φ ρ g
  same-results Φ ρ g = only-one Φ (ρ₀ ∘ ρ) (val g Φ id) g (recurse-is Φ (ρ₀ ∘ ρ) g) (from-there Φ ρ (val g Φ id) g (ThereSteps.recurse-is Φ ρ g))
