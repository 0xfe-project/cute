module Examples where

open import Equality
open import Syntax
open import Cubes.Base using (∙; _+)
open import Canonical
open import Composition
open import Composition.Functions
open import Composition.Paths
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

-- Sides that are given nowhere do not change the number. Here the result is proved to be the numeral, and not only computed.
without-sides : hcomp {◇} {r = start} {start} refl (absurd on-face ℕ) (plus (numeral 1) (numeral 2)) (all-equal (on-face {r = start}) _ _) refl ≡ numeral 3
without-sides = composed-over ∙ {start} {start} refl (absurd on-face ℕ) (plus (numeral 1) (numeral 2)) (all-equal (on-face {r = start}) _ _)

-- Sides at both ends of a line, where the numbers are written out, compute without the proof.
at-both-ends : hcomp {◇ ▷I} {r = opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl (numeral 2) (numeral 2) refl refl ≡ numeral 2
at-both-ends = refl

sides-that-compute : number (canonical-over (∙ +) (hcomp {r = opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl (plus (numeral 2) (numeral 3)) (numeral 5) refl refl)) ≡ 5
sides-that-compute = refl

-- Where the face is reached, the result is where the sides finish.
everywhere : number (canonical (hcomp {r = finish} {finish} refl (point (along {A = ℕ} (numeral 4) refl refl refl) refl (qI [ pF ]I) refl) (numeral 4) refl refl)) ≡ 4
everywhere = refl

-- A composition of functions is a function, and it computes at a number.
one-more : Tm Γ (Π ℕ ℕ)
one-more = lam (su (q refl) refl) refl

composed-function : Tm (◇ ▷I) (Π ℕ ℕ)
composed-function = compose (functions refl numbers) id {opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl one-more one-more refl

at-three : app composed-function refl (numeral 3) refl ≡ numeral 4
at-three = refl

-- A composition of paths is a path between the same ends, and here it is the path that stays at one.
at-one : Tm Γ (Path ℕ (numeral 1) (numeral 1))
at-one = along {A = ℕ} (numeral 1) refl refl refl

module Composed = Paths.At {◇ ▷I} {A = ℕ} {numeral 1} {numeral 1} refl numbers id {opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl at-one at-one refl

composed-path : Tm (◇ ▷I) (Path ℕ (numeral 1) (numeral 1))
composed-path = compose (paths refl numbers) id {opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl at-one at-one refl

composed-line : Composed.line ≡ numeral 1
composed-line = composed-over (∙ + +) {Composed.face} {Composed.faces} Composed.on-line Composed.sides Composed.base Composed.meet

composed-path-stays : composed-path ≡ at-one
composed-path-stays = Paths.same-along {◇ ▷I} {A = ℕ} {numeral 1} {numeral 1} refl numbers {σ = id} {t = Composed.line} {numeral 1} {d' = refl} {refl} composed-line
