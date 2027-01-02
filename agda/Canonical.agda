module Canonical where

open import Equality

-- Nothing is in it. Here, no context has variables.
data ⊥ : Prop where

open import Syntax
open import Cubes ⊥ using (cube-model)
open import Cubes.Base ⊥
open import Cubes.KanTypes ⊥ using (raw)
open import Moving.Elements ⊥ using (places)
open import Syntax.Kan
open import Terms.Fill using (module Fill)
open import Terms.FillEnd using (fill-finish)
open import Cubes.Recursion ⊥ using (Number; ze-number; su-number; unknown-number)
open import Cubes.Partial ⊥ using (Partly; known-value; unknown-value)
open import Cubes.Sums ⊥ using (either; from-inl; from-inr)
open import Cubes.Small ⊥ using (Never; from-variables; Only; only; only-there)
open import Induction
open import Terms.Numerals public
open import Terms.Faces public using (all-equal)
open Hold cube-model using (every-ty; every-tm)

record Canonical (t : Tm Γ ℕ) : Set where
  constructor _,_
  field
    number : Nat
    equal : t ≡ numeral number
open Canonical

read : ∀ {Ψ} {t : Tm (cube Ψ) ℕ} → Number Ψ t → Canonical t
read ze-number = zero , refl
read (su-number n) with read n
... | m , e = suc m , cong (λ t → su t refl) e
read (unknown-number () _ _ _ _)

-- Every number that depends on nothing but places is equal to a numeral.
canonical-over : ∀ Ψ (t : Tm (cube Ψ) ℕ) → Canonical t
canonical-over Ψ t = read (value (every-tm t) Ψ id (places Ψ id))

canonical : (t : Tm ◇ ℕ) → Canonical t
canonical = canonical-over ∙

-- The empty type has no element that depends on nothing but places.
none-over : ∀ Ψ → Tm (cube Ψ) Empty → ⊥
none-over Ψ u = nothing (value (every-tm u) Ψ id (places Ψ id))
  where
  nothing : Never → ⊥
  nothing (from-variables ())

none : Tm ◇ Empty → ⊥
none = none-over ∙

-- The type of terms that every type has
Everything : Ty Γ (suc zero)
Everything = Π (U zero) (Up (El (q refl)))

-- No term that depends on nothing but places is an element of every type.
consistent-over : ∀ Ψ → Tm (cube Ψ) Everything → ⊥
consistent-over Ψ t = none-over Ψ (lower {A = Empty} (app {A = U zero} {Up (El (q refl))} t refl (code Empty refl) refl) refl refl)

consistent : Tm ◇ Everything → ⊥
consistent = consistent-over ∙

-- A type that has elements at zero and none at the other numbers
only-zero : Tm Γ ℕ → Ty Γ (suc zero)
only-zero n = El (rec (U (suc zero)) (code (Up ℕ) refl) (code Everything refl) n refl)

zero-is-not-one-over : ∀ Ψ → ze {cube Ψ} refl ≡ su (ze refl) refl → ⊥
zero-is-not-one-over Ψ e = consistent-over Ψ (raise (ze refl) refl [ id ] sym (cong only-zero e))

zero-is-not-one : ze {◇} refl ≡ su (ze refl) refl → ⊥
zero-is-not-one = zero-is-not-one-over ∙

-- A path between numbers stays at one number, so its ends are equal.
path-ends : ∀ Ψ {m n : Tm (cube Ψ) ℕ} → Tm (cube Ψ) (Path ℕ m n) → m ≡ n
path-ends Ψ {m} {n} t = trans (cong (λ s → s [ ⟨ start ⟩I ] refl) stays) (trans (numeral-kept k ⟨ start ⟩I)
    (sym (trans (cong (λ s → s [ ⟨ finish ⟩I ] refl) stays) (numeral-kept k ⟨ finish ⟩I))))
  where
  along-place : Tm (cube (Ψ +)) ℕ
  along-place = point {A = ℕ} {m [ pI ] refl} {n [ pI ] refl} (t [ pI ] refl) refl qI refl
  k : Nat
  k = number (canonical-over (Ψ +) along-place)
  stays : along-place ≡ numeral k
  stays = equal (canonical-over (Ψ +) along-place)

no-path-from-zero-to-one : Tm ◇ (Path ℕ (ze refl) (su (ze refl) refl)) → ⊥
no-path-from-zero-to-one t = zero-is-not-one (path-ends ∙ t)

-- A number that is given only at the two ends of a line
at-ends : Tm Γ ℕ → Tm Γ ℕ → Tm (Γ ▷I ▷F opposite qI ∪ qI) ℕ
at-ends {Γ = Γ} m n = split {A = ℕ} {opposite (qI [ pF ]I)} {qI [ pF ]I} on-face (m [ pI ∘ pF ∘ pF ] refl) (n [ pI ∘ pF ∘ pF ] refl)
    (all-equal (trans (sym (cong (λ r → opposite (r [ pF ]I)) at-first)) on-face) _ _) refl
  where
  at-first : opposite (qI [ pF ∘ pF ]I) ≡ finish {Γ ▷I ▷F opposite qI ∪ qI ▷F opposite (qI [ pF ]I)}
  at-first = on-face

-- If a number on the whole line has these ends, they are equal.
filled : ∀ Ψ {m n : Tm (cube Ψ) ℕ} (t : Tm (cube Ψ ▷I) ℕ) → t [ pF ] refl ≡ at-ends m n → m ≡ n
filled Ψ {m} {n} t e = path-ends Ψ (along {A = ℕ} {m} {n} t
    (cong (λ u → u [ ⟨ start ⟩I ,F refl ] refl) e)
    (cong (λ u → u [ ⟨ finish ⟩I ,F refl ] refl) e) refl)

nothing-from-zero-to-one : (t : Tm (◇ ▷I) ℕ) → t [ pF ] refl ≡ at-ends (ze refl) (su (ze refl) refl) → ⊥
nothing-from-zero-to-one t e = zero-is-not-one (filled ∙ t e)

-- Where a composition of numbers depends on nothing but places, it is equal to its base.
composed-over : ∀ Ψ {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (cube Ψ ▷I ▷F s) ℕ) (a : Tm (cube Ψ) ℕ)
  (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) → comp {A = ℕ} {r} {s} c u a b refl ≡ a
composed-over Ψ {r} {s} c u a b = sym (path-ends Ψ (along {A = ℕ} (Fill.fill ℕ {r} {s} c u a b) (Fill.fill-start ℕ {r} {s} c u a b) (fill-finish ℕ {r} {s} c u a b) refl))

-- An element of a sum comes from one of its two types.
data One-side {A B : Ty Γ i} : Tm Γ (Sum A B) → Set where
  first-side : (t : Tm Γ A) → One-side (inl t refl)
  second-side : (t : Tm Γ B) → One-side (inr t refl)

one-side-over : ∀ Ψ {A B : Ty (cube Ψ) i} (u : Tm (cube Ψ) (Sum A B)) → One-side u
one-side-over Ψ {A} {B} u = side {L = here (raw (every-ty A)) (places Ψ id)} {here (raw (every-ty B)) (places Ψ id)} (value (every-tm u) Ψ id (places Ψ id))
  where
  side : ∀ {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {u} → Partly (either L K) u → One-side u
  side (known-value (from-inl {t} g)) = first-side t
  side (known-value (from-inr {t} g)) = second-side t
  side (unknown-value () _ _ _ _)

one-side : {A B : Ty ◇ i} (u : Tm ◇ (Sum A B)) → One-side u
one-side = one-side-over ∙

-- The unit type has only one.
only-one-over : ∀ Ψ (u : Tm (cube Ψ) Unit) → u ≡ unit refl
only-one-over Ψ u = is-unit (value (every-tm u) Ψ id (places Ψ id))
  where
  is-unit : ∀ {u} → Partly (only-there Ψ) u → u ≡ unit refl
  is-unit (known-value only) = refl
  is-unit (unknown-value () _ _ _ _)

only-one : (u : Tm ◇ Unit) → u ≡ unit refl
only-one = only-one-over ∙

-- A type that has an element where the sum is on its first side and none on the second
only-first : {A B : Ty Γ i} → Tm Γ (Sum A B) → Ty Γ zero
only-first {A = A} {B} u = El (cases {A = A} {B} (U zero) (code Unit refl) (code Empty refl) u refl)

sides-differ-over : ∀ Ψ {A B : Ty (cube Ψ) i} {t : Tm (cube Ψ) A} {u : Tm (cube Ψ) B} → inl {A = A} {B} t refl ≡ inr u refl → ⊥
sides-differ-over Ψ {A} {B} e = none-over Ψ (unit refl [ id ] sym (cong (only-first {A = A} {B}) e))
