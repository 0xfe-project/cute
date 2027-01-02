module Terms.Arithmetic where

open import Agda.Builtin.Nat using (_+_; _*_; _-_; div-helper; mod-helper; _<_; _==_)
open import Agda.Builtin.Bool
open import Equality
open import Syntax.Contexts using (Nat; zero; suc; Con; Tm)
open import Syntax.Numbers
open import Terms.Numerals

-- cute computes some functions on numerals directly, without unfolding them. It does so only for functions that satisfy the equations below.
-- Each of these functions gives the numeral that cute computes.

private
  variable
    m n : Nat

+-zero : (n : Nat) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : (k m n : Nat) → k + m + n ≡ k + (m + n)
+-assoc zero m n = refl
+-assoc (suc k) m n = cong suc (+-assoc k m n)

data _≤_ : Nat → Nat → Prop where
  from-zero : zero ≤ n
  both-more : m ≤ n → suc m ≤ suc n

same-≤ : (n : Nat) → n ≤ n
same-≤ zero = from-zero
same-≤ (suc n) = both-more (same-≤ n)

minus-≤ : (m j : Nat) → (m - j) ≤ m
minus-≤ zero zero = from-zero
minus-≤ zero (suc j) = from-zero
minus-≤ (suc m) zero = both-more (same-≤ m)
minus-≤ (suc m) (suc j) = more (minus-≤ m j)
  where
  more : ∀ {k n} → k ≤ n → k ≤ suc n
  more from-zero = from-zero
  more (both-more h) = both-more (more h)

-- Division by the number after m, and its remainder
quotient remainder : Nat → Nat → Nat
quotient n m = div-helper zero m n m
remainder n m = mod-helper zero m n m

module _ (m : Nat) where
  quotient-adds : (k n j : Nat) → div-helper k m n j ≡ k + div-helper zero m n j
  quotient-adds k zero j = sym (+-zero k)
  quotient-adds k (suc n) zero = trans (quotient-adds (suc k) n m) (trans (sym (+-suc k _)) (cong (k +_) (sym (quotient-adds (suc zero) n m))))
  quotient-adds k (suc n) (suc j) = quotient-adds k n j

  quotient-small : (k n j : Nat) → n ≤ j → div-helper k m n j ≡ k
  quotient-small k zero j h = refl
  quotient-small k (suc n) (suc j) (both-more h) = quotient-small k n j h

  quotient-step : (k n j : Nat) → div-helper k m (suc (n + j)) j ≡ div-helper (suc k) m n m
  quotient-step k n zero = cong (λ n → div-helper (suc k) m n m) (+-zero n)
  quotient-step k n (suc j) = trans (cong (λ n → div-helper k m n j) (+-suc n j)) (quotient-step k n j)

  quotient-from : (n j : Nat) → div-helper zero m n j ≡ quotient (n + m - j) m
  quotient-from zero j = sym (quotient-small zero (m - j) m (minus-≤ m j))
  quotient-from (suc n) zero = sym (quotient-step zero n m)
  quotient-from (suc n) (suc j) = quotient-from n j

  -- What cute computes for a division that has already begun
  quotient-begun : (k n j : Nat) → div-helper k m n j ≡ k + quotient (n + m - j) m
  quotient-begun k n j = trans (quotient-adds k n j) (cong (k +_) (quotient-from n j))

  remainder-small : (k n j : Nat) → n ≤ j → mod-helper k m n j ≡ k + n
  remainder-small k zero j h = sym (+-zero k)
  remainder-small k (suc n) (suc j) (both-more h) = trans (remainder-small (suc k) n j h) (sym (+-suc k n))

  remainder-large : (k n j : Nat) → mod-helper k m (suc (n + j)) j ≡ remainder n m
  remainder-large k n zero = cong (λ n → remainder n m) (+-zero n)
  remainder-large k n (suc j) = trans (cong (λ n → mod-helper (suc k) m n j) (+-suc n j)) (remainder-large (suc k) n j)

  -- This is division: the quotient times the divisor, and the remainder, which is smaller than the divisor, give the number back.
  remainder-≤ : (r n j : Nat) → (r + j) ≤ m → mod-helper r m n j ≤ m
  remainder-≤ r zero j h = before r j m h
    where
    before : ∀ r j m → (r + j) ≤ m → r ≤ m
    before zero j m h = from-zero
    before (suc r) j (suc m) (both-more h) = both-more (before r j m h)
  remainder-≤ r (suc n) zero h = remainder-≤ zero n m (same-≤ m)
  remainder-≤ r (suc n) (suc j) h = remainder-≤ (suc r) n j (at (+-suc r j) h)
    where
    at : ∀ {a b} → a ≡ b → a ≤ m → b ≤ m
    at refl h = h

  divided : (k r n j : Nat) → r + j ≡ m → div-helper k m n j * suc m + mod-helper r m n j ≡ k * suc m + (r + n)
  divided k r zero j h = cong (k * suc m +_) (sym (+-zero r))
  divided k r (suc n) zero h = trans (divided (suc k) zero n m refl)
    (trans (cong (λ x → suc (x + n)) (commute m (k * suc m)))
      (trans (cong suc (+-assoc (k * suc m) m n)) (trans (sym (+-suc (k * suc m) (m + n)))
        (cong (k * suc m +_) (trans (sym (+-suc m n)) (cong (_+ suc n) (sym (trans (sym (+-zero r)) h))))))))
    where
    commute : ∀ a b → a + b ≡ b + a
    commute zero b = sym (+-zero b)
    commute (suc a) b = trans (cong suc (commute a b)) (sym (+-suc b a))
  divided k r (suc n) (suc j) h = trans (divided k (suc r) n j (trans (sym (+-suc r j)) h)) (cong (k * suc m +_) (sym (+-suc r n)))

  division : (n : Nat) → quotient n m * suc m + remainder n m ≡ n
  division n = divided zero zero n m refl

  remainder-smaller : (n : Nat) → remainder n m ≤ m
  remainder-smaller n = remainder-≤ zero n m (same-≤ m)

module _ {Γ : Con} where
  zeroth : Tm Γ ℕ
  zeroth = ze refl

  after : Tm Γ ℕ → Tm Γ ℕ
  after t = su t refl

  Two Four : Set
  Two = Tm Γ ℕ → Tm Γ ℕ → Tm Γ ℕ
  Four = Tm Γ ℕ → Tm Γ ℕ → Tm Γ ℕ → Tm Γ ℕ → Tm Γ ℕ

  record Adds (f : Two) : Prop where
    field
      at-zero : ∀ m → f zeroth m ≡ m
      at-after : ∀ k m → f (after k) m ≡ after (f k m)

  record Multiplies (add f : Two) : Prop where
    field
      adds : Adds add
      at-zero : ∀ m → f zeroth m ≡ zeroth
      at-after : ∀ k m → f (after k) m ≡ add m (f k m)

  record Subtracts (f : Two) : Prop where
    field
      zero-zero : f zeroth zeroth ≡ zeroth
      after-zero : ∀ k → f (after k) zeroth ≡ after k
      zero-after : ∀ m → f zeroth (after m) ≡ zeroth
      after-after : ∀ k m → f (after k) (after m) ≡ f k m

  record Compares (f : Two) : Prop where
    field
      at-zero : ∀ m → f zeroth m ≡ f zeroth zeroth
      after-zero : ∀ k → f (after k) zeroth ≡ f (after zeroth) zeroth
      after-after : ∀ k m → f (after k) (after m) ≡ f k m

  record Matches (f : Two) : Prop where
    field
      zero-after : ∀ m → f zeroth (after m) ≡ f (after zeroth) zeroth
      after-zero : ∀ k → f (after k) zeroth ≡ f (after zeroth) zeroth
      after-after : ∀ k m → f (after k) (after m) ≡ f k m

  record Divides (f : Four) : Prop where
    field
      at-end : ∀ k m j → f k m zeroth j ≡ k
      at-step : ∀ k m n → f k m (after n) zeroth ≡ f (after k) m n m
      between : ∀ k m n j → f k m (after n) (after j) ≡ f k m n j

  record Remains (f : Four) : Prop where
    field
      at-end : ∀ k m j → f k m zeroth j ≡ k
      at-step : ∀ k m n → f k m (after n) zeroth ≡ f zeroth m n m
      between : ∀ k m n j → f k m (after n) (after j) ≡ f (after k) m n j

  addition : {f : Two} → Adds f → ∀ m n → f (numeral m) (numeral n) ≡ numeral (m + n)
  addition h zero n = Adds.at-zero h _
  addition h (suc m) n = trans (Adds.at-after h _ _) (cong after (addition h m n))

  multiplication : {add f : Two} → Multiplies add f → ∀ m n → f (numeral m) (numeral n) ≡ numeral (m * n)
  multiplication h zero n = Multiplies.at-zero h _
  multiplication {add} h (suc m) n = trans (Multiplies.at-after h _ _) (trans (cong (add (numeral n)) (multiplication h m n)) (addition (Multiplies.adds h) n (m * n)))

  subtraction : {f : Two} → Subtracts f → ∀ m n → f (numeral m) (numeral n) ≡ numeral (m - n)
  subtraction h zero zero = Subtracts.zero-zero h
  subtraction h zero (suc n) = Subtracts.zero-after h _
  subtraction h (suc m) zero = Subtracts.after-zero h _
  subtraction h (suc m) (suc n) = trans (Subtracts.after-after h _ _) (subtraction h m n)

  -- A comparison gives what the function gives for 0 and 0 if it holds, and what it gives for 1 and 0 if it does not.
  answer : Two → Bool → Tm Γ ℕ
  answer f true = f (numeral 0) (numeral 0)
  answer f false = f (numeral 1) (numeral 0)

  at-most : Nat → Nat → Bool
  at-most m n = m < suc n

  comparison : {f : Two} → Compares f → ∀ m n → f (numeral m) (numeral n) ≡ answer f (at-most m n)
  comparison h zero n = Compares.at-zero h _
  comparison h (suc m) zero = Compares.after-zero h _
  comparison h (suc m) (suc n) = trans (Compares.after-after h _ _) (comparison h m n)

  sameness : {f : Two} → Matches f → ∀ m n → f (numeral m) (numeral n) ≡ answer f (m == n)
  sameness h zero zero = refl
  sameness h zero (suc n) = Matches.zero-after h _
  sameness h (suc m) zero = Matches.after-zero h _
  sameness h (suc m) (suc n) = trans (Matches.after-after h _ _) (sameness h m n)

  dividing : {f : Four} → Divides f → ∀ k m n j → f (numeral k) (numeral m) (numeral n) (numeral j) ≡ numeral (k + quotient (n + m - j) m)
  dividing {f} h k m n j = trans (steps k n j) (cong numeral (quotient-begun m k n j))
    where
    steps : ∀ k n j → f (numeral k) (numeral m) (numeral n) (numeral j) ≡ numeral (div-helper k m n j)
    steps k zero j = Divides.at-end h _ _ _
    steps k (suc n) zero = trans (Divides.at-step h _ _ _) (steps (suc k) n m)
    steps k (suc n) (suc j) = trans (Divides.between h _ _ _ _) (steps k n j)

  module _ {f : Four} (h : Remains f) where
    remaining : ∀ k m n j → f (numeral k) (numeral m) (numeral n) (numeral j) ≡ numeral (mod-helper k m n j)
    remaining k m zero j = Remains.at-end h _ _ _
    remaining k m (suc n) zero = trans (Remains.at-step h _ _ _) (remaining zero m n m)
    remaining k m (suc n) (suc j) = trans (Remains.between h _ _ _ _) (remaining (suc k) m n j)

    remaining-small : ∀ k m n j → n ≤ j → f (numeral k) (numeral m) (numeral n) (numeral j) ≡ numeral (k + n)
    remaining-small k m n j s = trans (remaining k m n j) (cong numeral (remainder-small m k n j s))

    remaining-large : ∀ k m n j → f (numeral k) (numeral m) (numeral (suc (n + j))) (numeral j) ≡ numeral (remainder n m)
    remaining-large k m n j = trans (remaining k m (suc (n + j)) j) (cong numeral (remainder-large m k n j))
