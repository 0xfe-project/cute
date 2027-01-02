module Terms.PartsOnFaces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Terms.Faces using (all-equal)
open import Terms.TypesEqual using (on-types)
open import Terms.SolvedFaces
open import Terms.EqualParts using (Dependent; dependent; of-functions; of-pairs; place)
open import Terms.Larger using (larger)
open import Terms.TwoUniverses using (Π; Σ)
open import Syntax.Kan using (Unchanging)
open import Terms.CarriedFunctionsApplied using (Parts; parts; from-type; to-type; _[_]ᴾ; Unchanging-parts; second-at)

same-second : {A : Ty Γ i} {B B' : Ty (Γ ▷ A) j} → parts A B ≡ parts A B' → B ≡ B'
same-second {A = A} e = second-at (cong (_[ p ]ᴾ) e) (q {A = A} refl) (q refl) refl

private
  module _ {A : Ty Γ i} {r : Int Γ} where
    under : Sub (Γ ▷ A ▷F r [ p ]I) (Γ ▷F r ▷ A [ pF ]T)
    under = _,_[_] {A = A [ pF ]T} ((p ∘ pF) ,F on-face) (q {A = A} refl [ pF ] refl) refl

    second-on : {B B' : Ty (Γ ▷ A) j} → parts A B [ pF {r = r} ]ᴾ ≡ parts A B' [ pF ]ᴾ → B [ pF {r = r [ p ]I} ]T ≡ B' [ pF ]T
    second-on e = cong (_[ under ]T) (same-second e)

-- The parts of a type of functions or pairs are equal if they are equal on two faces that cover everything.
on-parts : {D E : Parts Γ i j} {r s : Int Γ} → r ∪ s ≡ finish → D [ pF {r = r} ]ᴾ ≡ E [ pF ]ᴾ → D [ pF {r = s} ]ᴾ ≡ E [ pF ]ᴾ → D ≡ E
on-parts {Γ = Γ} {i} {j} {D = parts A B} {parts A' B'} {r} {s} h a b = by (on-types {r = r} {s} h (cong from-type a) (cong from-type b)) B' a b
  where
  by : ∀ {A'} → A ≡ A' → ∀ B' → parts A B [ pF {r = r} ]ᴾ ≡ parts A' B' [ pF ]ᴾ → parts A B [ pF {r = s} ]ᴾ ≡ parts A' B' [ pF ]ᴾ → parts A B ≡ parts A' B'
  by refl B' a b = cong (parts A) (on-types {r = r [ p ]I} {s [ p ]I} (cong (_[ p ]I) h) (second-on {B = B} {B'} a) (second-on {B = B} {B'} b))

unchanging-parts-both : {D : Parts (Γ ▷I) i j} {r s : Int Γ} → Unchanging-parts D r → Unchanging-parts D s → Unchanging-parts D (r ∪ s)
unchanging-parts-both {D = D} {r} {s} c d = on-parts {r = r [ pF ∘ pI ]I} {s [ pF ∘ pI ]I} (cong (_[ pI ]I) (on-face {r = r ∪ s}))
  (cong (_[ ((pF ∘ pI ∘ pF) ,F on-face) ,I (qI [ pF ]I) ]ᴾ) c) (cong (_[ ((pF ∘ pI ∘ pF) ,F on-face) ,I (qI [ pF ]I) ]ᴾ) d)

parts-nowhere : {D E : Parts Γ i j} → start {Γ} ≡ finish → D ≡ E
parts-nowhere {D = D} {E} h = on-parts {r = start} {start} h (nowhere D E) (nowhere D E)
  where
  same-types : ∀ {Δ i} {A B : Ty Δ i} → start {Δ} ≡ finish → A ≡ B
  same-types {A = A} {B} h = cong El (all-equal {A = U _} h (code A refl) (code B refl))
  nowhere : (D E : Parts Γ i j) → D [ pF {r = start} ]ᴾ ≡ E [ pF ]ᴾ
  nowhere (parts A B) (parts A' B') = by (same-types on-face) _
    where
    by : ∀ {X} → A [ pF ]T ≡ X → ∀ Y → parts (A [ pF ]T) (B [ pF ↑ ]T) ≡ parts X Y
    by refl Y = cong (parts (A [ pF ]T)) (same-types (cong (_[ p ]I) on-face))

-- The parts stay the same on a face if they do so in the context of its solution.
unchanging-parts-solved : {o : Outline} {r : Int (context o)} (D : Parts (context o ▷I) i j) (S : Solved o r) →
  D [ S .replaced ↑I ]ᴾ ≡ D [ (S .replaced ∘ pI) ,I start ]ᴾ → Unchanging-parts D r
unchanging-parts-solved D S e = trans (cong (λ σ → D [ σ ↑I ]ᴾ) (sym (S .same-way))) (trans (cong (_[ S .reaches ↑I ]ᴾ) e) (cong (λ σ → D [ (σ ∘ pI) ,I start ]ᴾ) (S .same-way)))

-- A place that is the finish only where one of some solved faces holds
data Solvable (o : Outline) : Int (context o) → Set where
  nowhere : Solvable o start
  one : {r : Int (context o)} → Solution o r → Solvable o r
  either : {r s : Int (context o)} → Solvable o r → Solvable o s → Solvable o (r ∪ s)

unchanging-first : {A : Ty (Γ ▷I) i} {r s : Int Γ} → Unchanging A (r ∪ s) → Unchanging A r
unchanging-first {r = r} {s} c = cong (_[ (pF ,F cong (_∪ s [ pF ]I) (on-face {r = r})) ↑I ]T) c

unchanging-second : {A : Ty (Γ ▷I) i} {r s : Int Γ} → Unchanging A (r ∪ s) → Unchanging A s
unchanging-second {r = r} {s} c = cong (_[ (pF ,F cong (r [ pF ]I ∪_) (on-face {r = s})) ↑I ]T) c

private
  same-parts : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) j} {B' : Ty (Γ ▷ A') j} → dependent A B ≡ dependent A' B' → parts A B ≡ parts A' B'
  same-parts refl = refl

  same-in-solution : {o : Outline} {r : Int (context o)} {A : Ty (context o ▷I) i} (S : Solved o r) → Unchanging A r → A [ S .replaced ↑I ]T ≡ A [ (S .replaced ∘ pI) ,I start ]T
  same-in-solution S c = cong (_[ (S .replaced ,F S .holds) ↑I ]T) c

-- Where a type of functions or pairs stays the same along a line, its parts do so too.
functions-stay : {o : Outline} {r : Int (context o)} {k : Nat} (A : Ty (context o ▷I) i) (B : Ty (context o ▷I ▷ A) j) (s : k ≡ larger i j) →
  Solvable o r → Unchanging (Π A B s) r → Unchanging-parts (parts A B) r
functions-stay A B s nowhere c = parts-nowhere (cong (_[ pI ]I) on-face)
functions-stay A B s (one (never-holds h)) c = parts-nowhere (h (pF ∘ pI) (cong (_[ pI ]I) on-face))
functions-stay {o = o} A B s (one (solution S)) c = unchanging-parts-solved {o = o} (parts A B) S
  (same-parts (of-functions (place (without-faces (S .outline))) {s = s} {s' = s} (same-in-solution {o = o} {A = Π A B s} S c)))
functions-stay {o = o} A B s (either {r} {r'} v w) c = unchanging-parts-both {D = parts A B} {r} {r'}
  (functions-stay {o = o} A B s v (unchanging-first {A = Π A B s} {r} {r'} c)) (functions-stay {o = o} A B s w (unchanging-second {A = Π A B s} {r} {r'} c))

pairs-stay : {o : Outline} {r : Int (context o)} {k : Nat} (A : Ty (context o ▷I) i) (B : Ty (context o ▷I ▷ A) j) (s : k ≡ larger i j) →
  Solvable o r → Unchanging (Σ A B s) r → Unchanging-parts (parts A B) r
pairs-stay A B s nowhere c = parts-nowhere (cong (_[ pI ]I) on-face)
pairs-stay A B s (one (never-holds h)) c = parts-nowhere (h (pF ∘ pI) (cong (_[ pI ]I) on-face))
pairs-stay {o = o} A B s (one (solution S)) c = unchanging-parts-solved {o = o} (parts A B) S
  (same-parts (of-pairs (place (without-faces (S .outline))) {s = s} {s' = s} (same-in-solution {o = o} {A = Σ A B s} S c)))
pairs-stay {o = o} A B s (either {r} {r'} v w) c = unchanging-parts-both {D = parts A B} {r} {r'}
  (pairs-stay {o = o} A B s v (unchanging-first {A = Σ A B s} {r} {r'} c)) (pairs-stay {o = o} A B s w (unchanging-second {A = Σ A B s} {r} {r'} c))
