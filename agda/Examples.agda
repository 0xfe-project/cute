module Examples where

open import Equality
open import Syntax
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
