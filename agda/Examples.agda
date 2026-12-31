module Examples where

open import Equality
open import Syntax
open import Cubes.Base using (∙; _+)
open import Canonical
open import Composition
open import Composition.Basic using (numbers)
open import Composition.Functions
open import Composition.Paths
open import Composition.Pairs using () renaming (pairs to composed-pairs)
open import Transport using (Transport; Constant; Still; nowhere; transport; transport-on)
open import Transport.Basic using () renaming (numbers to numbers-stay)
open import Transport.Functions using () renaming (functions to carried-functions)
open import Transport.Pairs using () renaming (pairs to carried-pairs)
open import Transport.Paths using () renaming (paths to carried-paths)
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

-- The type of paths from m to a number that is a variable. It changes along every path of numbers.
from-number : Tm Γ ℕ → Ty (Γ ▷ ℕ) zero
from-number m = Path ℕ (m [ p ] refl) (q refl)

carried-from : (m : Tm Γ ℕ) → Transport (from-number m)
carried-from m = carried-paths refl numbers numbers-stay

along-path : {n o : Tm Γ ℕ} → Tm Γ (Path ℕ n o) → Sub (Γ ▷I) (Γ ▷ ℕ)
along-path {n = n} {o} b = pI , point {A = ℕ} {n [ pI ] refl} {o [ pI ] refl} (b [ pI ] refl) refl qI refl [ refl ]

module _ {n o : Tm Γ ℕ} (b : Tm Γ (Path ℕ n o)) where
  from-start : along-path {n = n} {o} b ∘ ⟨ start ⟩I ≡ ⟨ n ⟩
  from-start = refl

  to-finish : along-path {n = n} {o} b ∘ ⟨ finish ⟩I ≡ ⟨ o ⟩
  to-finish = refl

  -- An element is carried from the type for the start of the path to the type for its finish.
  carry-along : {A : Ty (Γ ▷ ℕ) i} → Transport A → Tm Γ (A [ ⟨ n ⟩ ]T) → Tm Γ (A [ ⟨ o ⟩ ]T)
  carry-along {A = A} T a = transport T (along-path {n = n} {o} b) start nowhere (a [ id ] cong (A [_]T) from-start) [ id ] cong (A [_]T) (sym to-finish)

-- A path that is carried along another one is both of them, one after the other.
joined : {m n o : Tm Γ ℕ} → Tm Γ (Path ℕ m n) → Tm Γ (Path ℕ n o) → Tm Γ (Path ℕ m o)
joined {m = m} {n} {o} a b = carry-along {n = n} {o} b (carried-from m) a

-- Functions whose arguments and results both change along the line
from-both : Tm Γ ℕ → Ty (Γ ▷ ℕ) zero
from-both m = Π (from-number m) (from-number m [ p ]T)

carried-both : (m : Tm Γ ℕ) → Transport (from-both m)
carried-both m = carried-functions refl (carried-from m) (carried-paths refl numbers numbers-stay)

carried-function : {m n o : Tm Γ ℕ} → Tm Γ (Path ℕ n o) → Tm Γ (from-both m [ ⟨ n ⟩ ]T) → Tm Γ (from-both m [ ⟨ o ⟩ ]T)
carried-function {m = m} {n} {o} b f = carry-along {n = n} {o} b (carried-both m) f

-- Along a constant line, a path stays the same where the face is reached.
standing : Tm Γ ℕ → Sub (Γ ▷I) (Γ ▷ ℕ)
standing n = ⟨ n ⟩ ∘ pI

stays-the-same : {m n : Tm Γ ℕ} (a : Tm Γ (from-number m [ ⟨ n ⟩ ]T)) (r : Int Γ) → transport (carried-from m) (standing n) r (Still.on refl) a [ pF {r = r} ] refl ≡ a [ pF ] refl
stays-the-same {m = m} {n} a r = transport-on (carried-from m) (standing n) r refl a pF on-face refl

-- A number together with a path to it from a number that is a variable
near : Ty (Γ ▷ ℕ) zero
near = Σ ℕ (Path ℕ (q refl [ p ] refl) (q refl))

carried-near : Transport (near {Γ})
carried-near = carried-pairs refl numbers-stay (carried-paths refl numbers numbers-stay)

composed-near : Composition (near {Γ})
composed-near = composed-pairs refl numbers (paths refl numbers) (carried-paths refl numbers numbers-stay)

at-itself : (n : Tm Γ ℕ) → Tm Γ (near [ ⟨ n ⟩ ]T)
at-itself n = pair {A = ℕ} {Path ℕ (n [ p ] refl) (q refl)} n (along {A = ℕ} {n} {n} (n [ pI ] refl) refl refl refl) refl

near-number : {X : Ty Γ zero} {n : Tm Γ ℕ} → Tm Γ X → X ≡ near [ ⟨ n ⟩ ]T → Tm Γ ℕ
near-number {n = n} t e = part₁ {A = ℕ} {Path ℕ (n [ p ] refl) (q refl)} t e refl

near-carried : {n o : Tm Γ ℕ} → Tm Γ (Path ℕ n o) → Tm Γ (near [ ⟨ o ⟩ ]T)
near-carried {n = n} {o} b = carry-along {n = n} {o} b carried-near (at-itself n)

canonical-near : {n o : Tm ◇ ℕ} (b : Tm ◇ (Path ℕ n o)) → Canonical (near-number {n = o} (near-carried {n = n} {o} b) refl)
canonical-near {n} {o} b = canonical (near-number {n = o} (near-carried {n = n} {o} b) refl)

-- Both parts of a pair of numbers stay the same.
carried-numbers : Transport (Σ (ℕ {Γ}) ℕ)
carried-numbers = carried-pairs refl numbers-stay numbers-stay

two-carried : (σ : Sub (Γ ▷I) Δ) → Tm Γ (Σ ℕ ℕ)
two-carried σ = transport carried-numbers σ start nowhere (pair (numeral 2) (numeral 3) refl)

parts-stay : (σ : Sub (Γ ▷I) Δ) → part₂ {A = ℕ} {ℕ} (two-carried σ) refl refl ≡ numeral 3
parts-stay σ = refl

-- The results about numbers hold for terms that were carried.
joined-ends : {m n o : Tm ◇ ℕ} → Tm ◇ (Path ℕ m n) → Tm ◇ (Path ℕ n o) → m ≡ o
joined-ends {m} {n} {o} a b = path-ends ∙ (joined {m = m} {n} {o} a b)

on-joined : {m n o : Tm ◇ ℕ} → Tm ◇ (Path ℕ m n) → Tm ◇ (Path ℕ n o) → Tm (◇ ▷I) ℕ
on-joined {m} {n} {o} a b = point {A = ℕ} {m [ pI ] refl} {o [ pI ] refl} (joined {m = m} {n} {o} a b [ pI ] refl) refl qI refl

canonical-on-joined : {m n o : Tm ◇ ℕ} (a : Tm ◇ (Path ℕ m n)) (b : Tm ◇ (Path ℕ n o)) → Canonical (on-joined {m} {n} {o} a b)
canonical-on-joined {m} {n} {o} a b = canonical-over (∙ +) (on-joined {m} {n} {o} a b)

-- Swapping the two sides of a sum, which computes on each side
swapped : {A B : Ty Γ i} → Tm Γ (Sum A B) → Tm Γ (Sum B A)
swapped {A = A} {B} u = cases {A = A} {B} (Sum (B [ p ]T) (A [ p ]T)) (inr (q refl) refl) (inl (q refl) refl) u refl

swapped-first : (t : Tm Γ ℕ) → swapped {A = ℕ} {ℕ} (inl t refl) ≡ inr t refl
swapped-first t = refl

swapped-second : (t : Tm Γ ℕ) → swapped {A = ℕ} {ℕ} (inr t refl) ≡ inl t refl
swapped-second t = refl

-- A number that is one side's number or zero
number-or-zero : Tm Γ (Sum ℕ Unit) → Tm Γ ℕ
number-or-zero u = cases {A = ℕ} {Unit} ℕ (q refl) (ze refl) u refl

canonical-side : (u : Tm ◇ (Sum ℕ Unit)) → Canonical (number-or-zero u)
canonical-side u = canonical (number-or-zero u)

-- Everything follows from an element of the empty type.
from-empty : (A : Ty Γ i) → Tm Γ Empty → Tm Γ A
from-empty A u = no-case (A [ p ]T) u refl
