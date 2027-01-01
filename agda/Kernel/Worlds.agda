module Kernel.Worlds where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Kernel.Heff hiding (Int; each)
open import Kernel.IntervalCorrect
import Kernel.Interval as K

-- What a variable of the kernel stands for: an element of a type, a place, or nothing yet
data Entry (Γ : Con) : Set where
  nothing : Entry Γ
  place : Int Γ → Entry Γ
  element : {i : Nat} (A : Ty Γ i) → Tm Γ A → Entry Γ

moved : Sub Δ Γ → Entry Γ → Entry Δ
moved σ nothing = nothing
moved σ (place r) = place (r [ σ ]I)
moved σ (element A t) = element (A [ σ ]T) (t [ σ ] refl)

moved-twice : (σ : Sub Δ Γ) (δ : Sub Θ Δ) (x : Entry Γ) → moved δ (moved σ x) ≡ moved (σ ∘ δ) x
moved-twice σ δ nothing = refl
moved-twice σ δ (place r) = refl
moved-twice σ δ (element A t) = refl

moved-id : (x : Entry Γ) → moved id x ≡ x
moved-id nothing = refl
moved-id (place r) = refl
moved-id (element A t) = refl

-- Two elements that are the same have the same type and are the same term.
data Is {Γ : Con} : Entry Γ → {i : Nat} (A : Ty Γ i) → Tm Γ A → Prop where
  is : {A : Ty Γ i} {t : Tm Γ A} → Is (element A t) A t

data Has-type {Γ : Con} : Entry Γ → (i : Nat) → Ty Γ i → Prop where
  has-type : {A : Ty Γ i} {t : Tm Γ A} → Has-type (element A t) i A

same-size : {A : Ty Γ i} {B : Ty Γ j} {t : Tm Γ A} {u : Tm Γ B} → element A t ≡ element B u → i ≡ j
same-size {i = i} {j = j} {A = A} {B} {t} {u} e = by (moving e has-type)
  where
  moving : ∀ {x y} → x ≡ y → Has-type x i A → Has-type y i A
  moving refl a = a
  by : Has-type (element B u) i A → i ≡ j
  by has-type = refl

same-type : {A B : Ty Γ i} {t : Tm Γ A} {u : Tm Γ B} → element A t ≡ element B u → A ≡ B
same-type {i = i} {A = A} {B} {t} {u} e = by (moving e has-type)
  where
  moving : ∀ {x y} → x ≡ y → Has-type x i A → Has-type y i A
  moving refl a = a
  by : Has-type (element B u) i A → A ≡ B
  by has-type = refl

same-term : {A : Ty Γ i} {t u : Tm Γ A} → element A t ≡ element A u → t ≡ u
same-term {A = A} {t} {u} e = by (moving e is)
  where
  moving : ∀ {x y} → x ≡ y → Is x A t → Is y A t
  moving refl a = a
  by : Is (element A u) A t → t ≡ u
  by is = refl

-- A family that depends on an equality moves along it.
taken : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
taken P e a = carry₀ (λ y _ → P y) a e

-- What each variable stands for. The variables of the kernel are counted from the oldest one.
World : Con → Set
World Γ = Nat → Entry Γ

Agrees : World Γ → Sub Δ Γ → (Nat → Int Δ) → Prop
Agrees {Γ = Γ} ρ σ at = ∀ n {r : Int Γ} → ρ n ≡ place r → at n ≡ r [ σ ]I

-- A point of the kernel stands for a place, whatever the variables without a meaning are taken to be.
record Point-is (ρ : World Γ) (r : K.Interval) (i : Int Γ) : Prop where
  constructor stands
  field
    stands-for : ∀ {Δ} (σ : Sub Δ Γ) at → Agrees ρ σ at → Meaning.point at r ≡ i [ σ ]I
open Point-is public

record Face-is (ρ : World Γ) (f : K.Face) (i : Int Γ) : Prop where
  constructor stands
  field
    stands-for : ∀ {Δ} (σ : Sub Δ Γ) at → Agrees ρ σ at → Meaning.face at f ≡ i [ σ ]I
open Face-is public

-- The world ρ, seen from Δ through σ, is what ρ' gives after the substitution s of the kernel.
record Through (ρ : World Γ) (s : K.Substitution) (ρ' : World Δ) (σ : Sub Δ Γ) : Prop where
  field
    places : ∀ {Θ} (δ : Sub Θ Δ) at → Agrees ρ' δ at → Agrees ρ (σ ∘ δ) (put at s)
    elements : ∀ n {i} {A : Ty Γ i} {t : Tm Γ A} → ρ n ≡ element A t → ρ' n ≡ moved σ (element A t)
open Through public

same-place : {r s : Int Γ} → place r ≡ place s → r ≡ s
same-place refl = refl

through-same : (ρ : World Γ) → Through ρ [] ρ id
through-same ρ .places δ at a = a
through-same ρ .elements n e = e

through-point : {ρ : World Γ} {s : K.Substitution} {ρ' : World Δ} {σ : Sub Δ Γ} {r : K.Interval} {i : Int Γ} →
  Point-is ρ r i → Through ρ s ρ' σ → Point-is ρ' (K.substitute s r) (i [ σ ]I)
through-point {s = s} {σ = σ} {r = r} p h .stands-for δ at a = trans (substitute-right at s r) (p .stands-for (σ ∘ δ) (put at s) (h .places δ at a))

through-then : {ρ : World Γ} {s t : K.Substitution} {ρ' : World Δ} {ρ'' : World Θ} {σ : Sub Δ Γ} {δ : Sub Θ Δ} →
  Through ρ s ρ' σ → Through ρ' t ρ'' δ → Through ρ (K.andThen s t) ρ'' (σ ∘ δ)
through-then {s = s} {t} {δ = δ} h k .places ν at a n e = trans (andThen-right at s t n) (h .places (δ ∘ ν) (put at t) (k .places ν at a) n e)
through-then {σ = σ} {δ} h k .elements n {A = A} {t} e = k .elements n (h .elements n e)

-- A new variable, which is a term or a place
_▷[_]_ : World Γ → Nat → (A : Ty Γ i) → World (Γ ▷ A)
(ρ ▷[ l ] A) n = if l == n then element (A [ p ]T) (q refl) else moved p (ρ n)

_▷I[_] : World Γ → Nat → World (Γ ▷I)
(ρ ▷I[ l ]) n = if l == n then place qI else moved pI (ρ n)

same-number : (n : Nat) → (n == n) ≡ True
same-number zero = refl
same-number (suc n) = same-number n

newest-element : (ρ : World Γ) (l : Nat) (A : Ty Γ i) → (ρ ▷[ l ] A) l ≡ element (A [ p ]T) (q refl)
newest-element ρ l A = if-yes (same-number l)

newest-place : (ρ : World Γ) (l : Nat) → (ρ ▷I[ l ]) l ≡ place qI
newest-place ρ l = if-yes (same-number l)

private
  moved-place : {σ : Sub Δ Γ} {x : Entry Γ} {r : Int Δ} {P : Prop} → moved σ x ≡ place r → (∀ {s} → x ≡ place s → s [ σ ]I ≡ r → P) → P
  moved-place {x = place s} e f = f refl (same-place e)

  clash : {A : Ty Γ i} {t : Tm Γ A} {r : Int Γ} {P : Prop} → element A t ≡ place r → P
  clash ()

  clash' : {A : Ty Γ i} {t : Tm Γ A} {r : Int Γ} {P : Prop} → place r ≡ element A t → P
  clash' ()

  unclaimed : {A : Ty Γ i} {t : Tm Γ A} {P : Prop} {x : Entry Γ} → x ≡ nothing → x ≡ element A t → P
  unclaimed refl ()

  unplaced : {r : Int Γ} {P : Prop} {x : Entry Γ} → x ≡ nothing → x ≡ place r → P
  unplaced refl ()

-- A new variable changes nothing about the others, if it had no meaning before.
past-element : (ρ : World Γ) (l : Nat) (A : Ty Γ i) → ρ l ≡ nothing → Through ρ [] (ρ ▷[ l ] A) p
past-element ρ l A free .places δ at a n {r} e with answer (l == n)
... | yes h = unplaced (trans (sym (cong ρ (same l n h))) free) e
... | no h = a n (trans (if-no h) (cong (moved p) e))
past-element ρ l A free .elements n e with answer (l == n)
... | yes h = unclaimed (trans (sym (cong ρ (same l n h))) free) e
... | no h = trans (if-no h) (cong (moved p) e)

past-place : (ρ : World Γ) (l : Nat) → ρ l ≡ nothing → Through ρ [] (ρ ▷I[ l ]) pI
past-place ρ l free .places δ at a n {r} e with answer (l == n)
... | yes h = unplaced (trans (sym (cong ρ (same l n h))) free) e
... | no h = a n (trans (if-no h) (cong (moved pI) e))
past-place ρ l free .elements n e with answer (l == n)
... | yes h = unclaimed (trans (sym (cong ρ (same l n h))) free) e
... | no h = trans (if-no h) (cong (moved pI) e)

-- Putting a point for the variable of a line
put-place : {ρ : World Γ} {s : K.Substitution} {ρ' : World Δ} {σ : Sub Δ Γ} (l : Nat) {r : K.Interval} {i : Int Δ} →
  Through ρ s ρ' σ → Point-is ρ' r i → Through (ρ ▷I[ l ]) ((l , r) ∷ s) ρ' (σ ,I i)
put-place {σ = σ} l {i = i} h p .places δ at a n {r} e with answer (l == n)
... | yes k = trans (if-yes k) (trans (p .stands-for δ at a) (cong (_[ (σ ∘ δ) ,I (i [ δ ]I) ]I) (same-place (trans (sym (if-yes k)) e))))
... | no k = moved-place (trans (sym (if-no k)) e) λ {s} e₁ e₂ → trans (if-no k) (trans (h .places δ at a n e₁) (cong (_[ (σ ∘ δ) ,I (i [ δ ]I) ]I) e₂))
put-place {ρ = ρ} {σ = σ} l {i = i} h p .elements n {A = A} {t} e with answer (l == n)
... | yes k = clash' (trans (sym (if-yes k)) e)
... | no k = image (ρ n) refl (trans (sym (if-no k)) e)
  where
  image : (x : Entry _) → ρ n ≡ x → moved pI x ≡ element A t → _ ≡ moved (σ ,I i) (element A t)
  image (element B u) e₁ e₂ = trans (h .elements n e₁) (cong (moved (σ ,I i)) e₂)
