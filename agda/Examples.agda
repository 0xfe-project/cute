module Examples where

open import Equality
open import Syntax
open import Canonical
open import Cubes.Base ⊥ using (∙; _+)
open import Terms.TypesEqual using (unchanging-nowhere)
open import Terms.Gluing
open import Terms.Equivalences using (Equivalence; map-of; call)
open import Terms.Arithmetic using (Adds; addition)
open import Terms.Univalence using (carried; univalence-computes)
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
without-sides : comp {◇} {A = ℕ} {start} {start} refl (absurd on-face ℕ) (plus (numeral 1) (numeral 2)) (all-equal (on-face {r = start}) _ _) refl ≡ numeral 3
without-sides = composed-over ∙ {start} {start} refl (absurd on-face ℕ) (plus (numeral 1) (numeral 2)) (all-equal (on-face {r = start}) _ _)

-- Sides at both ends of a line, where the numbers are written out, compute without the proof.
at-both-ends : comp {◇ ▷I} {A = ℕ} {opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl (numeral 2) (numeral 2) refl refl ≡ numeral 2
at-both-ends = refl

sides-that-compute : number (canonical-over (∙ +) (comp {A = ℕ} {opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl (plus (numeral 2) (numeral 3)) (numeral 5) refl refl)) ≡ 5
sides-that-compute = refl

-- Where the face is reached, the result is where the sides finish.
where-reached : number (canonical (comp {A = ℕ} {finish} {finish} refl (point (along {A = ℕ} (numeral 4) refl refl refl) refl (qI [ pF ]I) refl) (numeral 4) refl refl)) ≡ 4
where-reached = refl

-- A composition of functions is a function, and it computes at a number.
one-more : Tm Γ (Π ℕ ℕ)
one-more = lam (su (q refl) refl) refl

composed-function : Tm (◇ ▷I) (Π ℕ ℕ)
composed-function = comp {A = Π ℕ ℕ} {opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl one-more one-more refl refl

at-three : app composed-function refl (numeral 3) refl ≡ numeral 4
at-three = cong (λ f → app {A = ℕ} {B = ℕ} f refl (numeral 3) refl) (comp-Π (family ℕ ℕ) {opposite qI ∪ qI} {opposite (qI [ pI ]I) ∪ qI [ pI ]I} refl one-more one-more refl)

-- The type of paths from m to a number that is a variable. It changes along every path of numbers.
from-number : Tm Γ ℕ → Ty (Γ ▷ ℕ) zero
from-number m = Path ℕ (m [ p ] refl) (q refl)

along-path : {n o : Tm Γ ℕ} → Tm Γ (Path ℕ n o) → Sub (Γ ▷I) (Γ ▷ ℕ)
along-path {n = n} {o} b = pI , point {A = ℕ} {n [ pI ] refl} {o [ pI ] refl} (b [ pI ] refl) refl qI refl [ refl ]

-- An element is carried from the type for the start of a path to the type for its finish.
carry-along : {n o : Tm Γ ℕ} → Tm Γ (Path ℕ n o) → (A : Ty (Γ ▷ ℕ) i) → Tm Γ (A [ ⟨ n ⟩ ]T) → Tm Γ (A [ ⟨ o ⟩ ]T)
carry-along {n = n} {o} b A a = transp (A [ along-path {n = n} {o} b ]T) start (unchanging-nowhere {A = A [ along-path {n = n} {o} b ]T}) a refl

-- A path that is carried along another one is both of them, one after the other.
joined : {m n o : Tm Γ ℕ} → Tm Γ (Path ℕ m n) → Tm Γ (Path ℕ n o) → Tm Γ (Path ℕ m o)
joined {m = m} {n} {o} a b = carry-along {n = n} {o} b (from-number m) a

-- Functions whose arguments and results both change along the line
from-both : Tm Γ ℕ → Ty (Γ ▷ ℕ) zero
from-both m = Π (from-number m) (from-number m [ p ]T)

carried-function : {m n o : Tm Γ ℕ} → Tm Γ (Path ℕ n o) → Tm Γ (from-both m [ ⟨ n ⟩ ]T) → Tm Γ (from-both m [ ⟨ o ⟩ ]T)
carried-function {m = m} {n} {o} b f = carry-along {n = n} {o} b (from-both m) f

-- Along a line that stays the same, every element stays the same.
stays-the-same : (A : Ty Γ i) (a : Tm Γ A) → transp (A [ pI ]T) finish refl a refl ≡ a
stays-the-same A a = refl

-- A number together with a path to it from a number that is a variable
near : Ty (Γ ▷ ℕ) zero
near = Σ ℕ (Path ℕ (q refl [ p ] refl) (q refl))

at-itself : (n : Tm Γ ℕ) → Tm Γ (near [ ⟨ n ⟩ ]T)
at-itself n = pair {A = ℕ} {Path ℕ (n [ p ] refl) (q refl)} n (along {A = ℕ} {n} {n} (n [ pI ] refl) refl refl refl) refl

near-number : {X : Ty Γ zero} {n : Tm Γ ℕ} → Tm Γ X → X ≡ near [ ⟨ n ⟩ ]T → Tm Γ ℕ
near-number {n = n} t e = part₁ {A = ℕ} {Path ℕ (n [ p ] refl) (q refl)} t e refl

near-carried : {n o : Tm Γ ℕ} → Tm Γ (Path ℕ n o) → Tm Γ (near [ ⟨ o ⟩ ]T)
near-carried {n = n} {o} b = carry-along {n = n} {o} b near (at-itself n)

canonical-near : {n o : Tm ◇ ℕ} (b : Tm ◇ (Path ℕ n o)) → Canonical (near-number {n = o} (near-carried {n = n} {o} b) refl)
canonical-near {n} {o} b = canonical (near-number {n = o} (near-carried {n = n} {o} b) refl)

-- The results about numbers hold for terms that were carried, also along a type that is only known as an element of a universe.
joined-ends : {m n o : Tm ◇ ℕ} → Tm ◇ (Path ℕ m n) → Tm ◇ (Path ℕ n o) → m ≡ o
joined-ends {m} {n} {o} a b = path-ends ∙ (joined {m = m} {n} {o} a b)

from-a-path-of-types : (A : Tm ◇ (Path (U zero) (code ℕ refl) (code ℕ refl))) (n : Tm ◇ ℕ) → Tm ◇ ℕ
from-a-path-of-types A n = transp (El line) start (unchanging-nowhere {A = El line}) n refl
  where
  line : Tm (◇ ▷I) (U zero)
  line = point {A = U zero} {code ℕ refl} {code ℕ refl} (A [ pI ] refl) refl qI refl

canonical-along-types : (A : Tm ◇ (Path (U zero) (code ℕ refl) (code ℕ refl))) (n : Tm ◇ ℕ) → Canonical (from-a-path-of-types A n)
canonical-along-types A n = canonical (from-a-path-of-types A n)

-- A composition of types is a type, and gluing and ungluing an element gives the element back.
glued-again : (g : Gluing Γ i) (t : Tm (Γ ▷F face g) (on g)) (b : Tm Γ (under g)) (h : Fits g t b) → unglue {g = g} (glue {g = g} t b h refl) refl refl ≡ b
glued-again g t b h = refl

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

-- Carrying a number along the line that an equivalence gives is applying the equivalence.
carried-number : (e : Tm ◇ (Equivalence ℕ ℕ)) (n : Tm ◇ ℕ) → carried ℕ ℕ e n ≡ call (map-of e) n
carried-number e n = path-ends ∙ (univalence-computes ℕ ℕ e n)

-- Adding numbers by recursion on the second one satisfies the equations that cute asks for, so cute may compute it directly.
plus-adds : Adds {Γ} (λ k m → plus m k)
plus-adds = record { at-zero = λ m → refl ; at-after = λ k m → refl }

added : plus {Γ} (numeral 22) (numeral 20) ≡ numeral 42
added = addition plus-adds 20 22
