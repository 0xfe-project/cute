module Examples where

open import Equality
open import Syntax
open import Cubes.Base using (∙; _+)
open import Canonical
open Canonical.Canonical

plus : Tm Γ ℕ → Tm Γ ℕ → Tm Γ ℕ
plus m n = rec ℕ m (su (q refl) refl) n refl

-- The proof finds the number.
two-and-three : number (canonical (plus (numeral 2) (numeral 3))) ≡ 5
two-and-three = refl

double : Tm Γ (Π ℕ ℕ)
double = lam (plus (q refl) (q refl)) refl

doubled : number (canonical (app double refl (numeral 3) refl)) ≡ 6
doubled = refl

-- Functions on numbers with equal values are equal.
at-newest : Tm Γ (Π ℕ ℕ) → Tm (Γ ▷ ℕ) ℕ
at-newest f = app {A = ℕ} {B = ℕ} (f [ p ] refl) refl (q refl) refl

extensionality : {f g : Tm Γ (Π ℕ ℕ)} → Tm (Γ ▷ ℕ) (Path ℕ (at-newest f) (at-newest g)) → Tm Γ (Path (Π ℕ ℕ) f g)
extensionality {f = f} {g} h =
  along {A = Π ℕ ℕ} {f} {g} (lam {A = ℕ} {B = ℕ} values refl) (Πη {A = ℕ} {ℕ} {f}) (Πη {A = ℕ} {ℕ} {g}) refl
  where
  values : Tm (_ ▷I ▷ ℕ) ℕ
  values = point {A = ℕ} {at-newest f [ pI ↑ ] refl} {at-newest g [ pI ↑ ] refl} (h [ pI ↑ ] refl) refl (qI [ p ]I) refl

point-of-path : number (canonical (point (along {◇} {A = ℕ} (numeral 7) refl refl refl) refl start refl)) ≡ 7
point-of-path = refl

-- A path that stays at three has equal ends.
stays-at-three : plus {◇} (numeral 1) (numeral 2) ≡ numeral 3
stays-at-three = path-ends ∙ (along {A = ℕ} (numeral 3) refl refl refl)

-- A number that depends on a place is computed in the same way.
at-a-place : number (canonical-over (∙ +) (point (along {A = ℕ} (plus (numeral 1) (numeral 2)) refl refl refl) refl qI refl)) ≡ 3
at-a-place = refl

-- A number given on two faces is computed from the one that is reached.
on-two-faces : number (canonical (split {A = ℕ} {start} {finish} refl (numeral 2) (numeral 5) (all-equal (cong (_[ pF ]I) (on-face {r = start})) _ _) refl)) ≡ 5
on-two-faces = refl

-- The two ends of a line together are not the whole line, but a number can be given on both.
at-the-start : number (canonical (at-ends (numeral 2) (numeral 5) [ ⟨ start ⟩I ,F refl ] refl)) ≡ 2
at-the-start = refl

at-the-finish : number (canonical (at-ends (numeral 2) (numeral 5) [ ⟨ finish ⟩I ,F refl ] refl)) ≡ 5
at-the-finish = refl
