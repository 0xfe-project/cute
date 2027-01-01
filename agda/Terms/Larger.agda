module Terms.Larger where

open import Equality
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

infix 4 _≤_

-- The larger of two universes
larger : Nat → Nat → Nat
larger zero j = j
larger (suc i) zero = suc i
larger (suc i) (suc j) = suc (larger i j)

-- How far it is from one universe to another that is not below it
data _≤_ (i : Nat) : Nat → Set where
  same : i ≤ i
  next : ∀ {k} → i ≤ k → i ≤ suc k

next-both : ∀ {i k} → i ≤ k → suc i ≤ suc k
next-both same = same
next-both (next e) = next (next-both e)

from-zero : ∀ k → zero ≤ k
from-zero zero = same
from-zero (suc k) = next (from-zero k)

first-below : ∀ i j → i ≤ larger i j
first-below zero j = from-zero j
first-below (suc i) zero = same
first-below (suc i) (suc j) = next-both (first-below i j)

second-below : ∀ i j → j ≤ larger i j
second-below zero j = same
second-below (suc i) zero = from-zero (suc i)
second-below (suc i) (suc j) = next-both (second-below i j)

first-fits : ∀ {i j k} → k ≡ larger i j → i ≤ k
first-fits {i} {j} s = carry₀ (λ k _ → i ≤ k) (first-below i j) (sym s)

second-fits : ∀ {i j k} → k ≡ larger i j → j ≤ k
second-fits {i} {j} s = carry₀ (λ k _ → j ≤ k) (second-below i j) (sym s)

-- From a universe to itself there is no step.
distance : ∀ {i k} → i ≤ k → Nat
distance same = zero
distance (next e) = suc (distance e)

reached : ∀ {i k} (e : i ≤ k) → distance e + i ≡ k
reached same = refl
reached (next e) = cong suc (reached e)

only-same : ∀ {i} (e : i ≤ i) → e ≡ same
only-same e = by e refl
  where
  data Never : Prop where
  too-far : ∀ d i → suc d + i ≡ i → Never
  too-far d (suc i) e = too-far d i (trans (sym (+-suc d i)) (one-less e))
    where
    one-less : ∀ {m n} → suc m ≡ suc n → m ≡ n
    one-less refl = refl
    +-suc : ∀ m n → m + suc n ≡ suc (m + n)
    +-suc zero n = refl
    +-suc (suc m) n = cong suc (+-suc m n)
  never : ∀ {P : Prop} → Never → P
  never ()
  by : ∀ {i k} (e : i ≤ k) (h : k ≡ i) → carry₀ (λ k _ → i ≤ k) e h ≡ same
  by same h = refl
  by {i} (next e) h = never (too-far (distance e) i (trans (cong suc (reached e)) h))

-- An equality of universes is a proposition. This is the same knowledge as data, so that something that is not a proposition can be built from it.
data Same (m : Nat) : Nat → Set where
  same : Same m m

next-same : ∀ {m n} → Same m n → Same (suc m) (suc n)
next-same same = same

known : ∀ {m n} → m ≡ n → Same m n
known {zero} {zero} e = same
known {suc m} {suc n} e = next-same (known (one-less e))
  where
  one-less : ∀ {m n} → suc m ≡ suc n → m ≡ n
  one-less refl = refl

known-same : ∀ {m} (e : m ≡ m) → known e ≡ same
known-same {zero} e = refl
known-same {suc m} e = cong next-same (known-same {m} refl)
{-# REWRITE known-same #-}
