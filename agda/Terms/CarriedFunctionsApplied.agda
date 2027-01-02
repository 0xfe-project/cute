module Terms.CarriedFunctionsApplied where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
import Syntax.Functions as S
open import Terms.TypesEqual
open import Terms.Larger hiding (reached)
open import Terms.TwoUniverses
open import Terms.LargerOperations
open import Terms.CarriedAlong

private variable
  k : Nat

-- The two parts of a type of functions or pairs, which can be in different universes
record Parts (Γ : Con) (i j : Nat) : Set where
  constructor parts
  field
    from-type : Ty Γ i
    to-type : Ty (Γ ▷ from-type) j
open Parts public

_[_]ᴾ : Parts Γ i j → Sub Δ Γ → Parts Δ i j
parts A B [ σ ]ᴾ = parts (A [ σ ]T) (B [ σ ↑ ]T)

-- Both parts stay the same along a line where r is reached.
Unchanging-parts : Parts (Γ ▷I) i j → Int Γ → Prop
Unchanging-parts D r = D [ pF {r = r} ↑I ]ᴾ ≡ D [ (pF {r = r} ∘ pI) ,I start ]ᴾ

first-unchanging : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (r : Int Γ) → Unchanging-parts (parts A B) r → Unchanging A r
first-unchanging A B r d = cong from-type d

opaque
  unfolding back-to

  back-to-larger : (e : i ≤ k) (A : Ty (Γ ▷I) i) (r : Int Γ) (c' : Unchanging (in-larger e A) r) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) (l : Int Γ) →
    back-to (in-larger e A) r c' (put-in {A = A [ ⟨ finish ⟩I ]T} e a refl) l refl ≡ put-in {A = A [ ⟨ l ⟩I ]T} e (back-to A r c a l refl) refl
  back-to-larger e A r c' c a l = transp-in-larger e (A [ pI ,I (l [ pI ]I ∪ opposite qI) ]T) (r ∪ l) (back-unchanging (in-larger e A) r l c') (back-unchanging A r l c) (put-in {A = A [ ⟨ finish ⟩I ]T} e a refl)

-- An element is taken out in the same way at an equal type.
take-out-at : {A A' : Ty Γ i} {C : Ty Γ k} (e : i ≤ k) (h : A' ≡ A) (t : Tm Γ C) (c : C ≡ in-larger e A) (c' : C ≡ in-larger e A') → take-out {A = A'} e t c' refl ≡ take-out {A = A} e t c h
take-out-at e refl t c c' = refl

module In-two {Γ : Con} {i j k : Nat} (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (e : i ≤ k) (f : j ≤ k) (r : Int Γ) where
  A' : Ty (Γ ▷I) k
  A' = in-larger e A

  B' : Ty (Γ ▷I ▷ A') k
  B' = in-larger f (B [ lowered e ]T)

  module _ (t : Tm Γ (S.Π A' B' [ ⟨ start ⟩I ]T)) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) where
    a' : Tm Γ (A' [ ⟨ finish ⟩I ]T)
    a' = put-in {A = A [ ⟨ finish ⟩I ]T} e a refl

    moved : Tm (Γ ▷I) A → Tm (Γ ▷I) A'
    moved b = put-in {A = A} e b refl

    at-start : (b : Tm (Γ ▷I) A) → Tm Γ (B [ along A b ∘ ⟨ start ⟩I ]T)
    at-start b = take-out {A = B [ along A b ∘ ⟨ start ⟩I ]T} f (S.app {A = A' [ ⟨ start ⟩I ]T} {B' [ ⟨ start ⟩I ↑ ]T} t refl (moved b [ ⟨ start ⟩I ] refl) refl) refl refl

    lower-result : ∀ b u' (u : Unchanging (B [ along A b ]T) r) h' (h : B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T ≡ B [ along A b ∘ ⟨ finish ⟩I ]T) →
      take-out {A = B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T} f (In-one.applied A' B' r t (moved b) u' a' h') refl refl ≡ transp (B [ along A b ]T) r u (at-start b) h
    lower-result b u' u h' h = trans (cong (λ v → take-out {A = B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T} f (v [ id ] h') refl refl)
      (transp-in-larger f (B [ along A b ]T) r u' u (S.app {A = A' [ ⟨ start ⟩I ]T} {B' [ ⟨ start ⟩I ↑ ]T} t refl (moved b [ ⟨ start ⟩I ] refl) refl)))
      (take-out-at f h (put-in {A = B [ along A b ∘ ⟨ finish ⟩I ]T} f (transp (B [ along A b ]T) r u (at-start b) refl) h') h' refl)

    for-moved : ∀ g b' b → b' ≡ moved b → In-one.Applied-to A' B' r t g a' b' → (u : Unchanging (B [ along A b ]T) r) (h : B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T ≡ B [ along A b ∘ ⟨ finish ⟩I ]T) →
      take-out {A = B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T} f (S.app {A = A' [ ⟨ finish ⟩I ]T} {B' [ ⟨ finish ⟩I ↑ ]T} g refl a' refl) refl refl ≡ transp (B [ along A b ]T) r u (at-start b) h
    for-moved g _ b refl e u h = trans (cong (λ v → take-out {A = B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T} f v refl refl) (In-one.result e (in-larger-unchanging f {B [ along A b ]T} {r} u) (cong (in-larger f) h)))
      (lower-result b _ u _ h)

larger-parts : i ≤ k → j ≤ k → Parts Γ i j → Family Γ k
larger-parts e f (parts A B) = family (in-larger e A) (in-larger f (B [ lowered e ]T))

module Apply-moved {Γ : Con} {i j k : Nat} (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (e : i ≤ k) (f : j ≤ k) (r : Int Γ) (c : Unchanging (S.Π (in-larger e A) (in-larger f (B [ lowered e ]T))) r)
  (d : Unchanging-parts (parts A B) r) (t : Tm Γ (S.Π (in-larger e A) (in-larger f (B [ lowered e ]T)) [ ⟨ start ⟩I ]T)) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) where
  open In-two A B e f r

  b : Tm (Γ ▷I) A
  b = carried-back A r (first-unchanging A B r d) a

  cA : Unchanging A' r
  cA = in-larger-unchanging e {A} {r} (first-unchanging A B r d)

  both-stay : Unchanging₂ (family A' B') r
  both-stay = cong (larger-parts e f) d

  g : Tm Γ (S.Π A' B' [ ⟨ finish ⟩I ]T)
  g = transp (S.Π A' B') r c t refl

  opaque
    b' : Tm (Γ ▷I) A'
    b' = carried-back A' r cA (a' t a)

    is-moved : b' ≡ moved t a b
    is-moved = back-to-larger e (A [ pI ↑I ]T) (r [ pI ]I) (unchanging-at {A = A'} {r} cA pI) (unchanging-at {A = A} {r} (first-unchanging A B r d) pI) (a [ pI ] refl) qI

    first-step : In-one.Applied-to A' B' r t g (a' t a) b'
    first-step = Two-step.for-carried A' B' r c both-stay cA t (a' t a)

data Both (P Q : Prop) : Prop where
  both : P → Q → Both P Q

-- Applying a function that was carried along a line: the argument is carried back, the function is applied to it at the start, and the result is carried.
module Carry {Γ : Con} {i j k : Nat} (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : k ≡ Terms.Larger.larger i j) (r : Int Γ) (t : Tm Γ (Π A B s [ ⟨ start ⟩I ]T)) where
  carried-result : (b : Tm (Γ ▷I) A) → Unchanging (B [ along A b ]T) r → D ≡ B [ along A b ∘ ⟨ finish ⟩I ]T → Tm Γ D
  carried-result b u h = transp (B [ along A b ]T) r u (app {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} {s} t refl (b [ ⟨ start ⟩I ] refl) refl) h

  record Carried-to (g : Tm Γ (Π A B s [ ⟨ finish ⟩I ]T)) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) (b : Tm (Γ ▷I) A) : Prop where
    constructor carried-to
    field
      result : ∀ u h → app {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ↑ ]T} {s} g refl a refl ≡ carried-result b u h

  private
    e : i ≤ k
    e = first-fits s
    f : j ≤ k
    f = second-fits s
    module I = In-two A B e f r

  opaque
    unfolding Π

    In-larger : Tm Γ (Π A B s [ ⟨ finish ⟩I ]T) → Tm Γ (A [ ⟨ finish ⟩I ]T) → Tm (Γ ▷I) A → Tm (Γ ▷I) I.A' → Prop
    In-larger g a b b' = Both (b' ≡ I.moved t a b) (In-one.Applied-to I.A' I.B' r t g (I.a' t a) b')

    from-larger : ∀ g a b b' → In-larger g a b b' → Carried-to g a b
    from-larger g a b b' (both m e) .Carried-to.result u h = I.for-moved t a g b' b m e u h

  opaque
    unfolding Π In-larger

    function-carried : (c : Unchanging (Π A B s) r) (d : Unchanging-parts (parts A B) r) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) → Carried-to (transp (Π A B s) r c t refl) a (carried-back A r (first-unchanging A B r d) a)
    function-carried c d a = from-larger (transp (Π A B s) r c t refl) a (carried-back A r (first-unchanging A B r d) a) M.b' (both M.is-moved M.first-step)
      where module M = Apply-moved A B e f r c d t a

-- Where the line stays the same, so does the element that is carried back.
opaque
  unfolding back-to

  place-same : (A : Ty (Γ ▷I) i) (r : Int Γ) → Unchanging A r → r ≡ finish → ∀ l l' → A [ ⟨ l ⟩I ]T ≡ A [ ⟨ l' ⟩I ]T
  place-same A r c f l l' = trans (cong (_[ (id ,F f) ,I l ]T) c) (sym (cong (_[ (id ,F f) ,I l' ]T) c))

  back-to-stays : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) (l : Int Γ) (f : r ≡ finish) → back-to A r c a l refl ≡ a [ id ] place-same A r c f l finish
  back-to-stays A r c a l f = transp-reached {A = A [ pI ,I (l [ pI ]I ∪ opposite qI) ]T} {r = r ∪ l} {c = back-unchanging A r l c} {t = a} {d = refl} (cong (_∪ l) f)

second-at : {D D' : Parts Γ i j} (e : D ≡ D') (b : Tm Γ (from-type D)) (b' : Tm Γ (from-type D')) → b ≡ b' [ id ] cong from-type e → to-type D [ ⟨ b ⟩ ]T ≡ to-type D' [ ⟨ b' ⟩ ]T
second-at refl b b' refl = refl

carried-back-stays : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) (l : Int Δ) →
  carried-back A r c a [ σ ,I l ] refl ≡ a [ σ ] place-same (A [ σ ↑I ]T) (r [ σ ]I) (unchanging-at {A = A} {r} c σ) f l finish
carried-back-stays A r c a σ f l = back-to-stays (A [ σ ↑I ]T) (r [ σ ]I) (unchanging-at {A = A} {r} c σ) (a [ σ ] refl) l f

same-both : {C X Y : Ty Γ i} (a : Tm Γ C) {x : Tm Γ X} {y : Tm Γ Y} (f : X ≡ C) (g : Y ≡ C) (h : X ≡ Y) → x ≡ a [ id ] f → y ≡ a [ id ] g → x ≡ y [ id ] h
same-both a refl refl refl refl refl = refl

unchanging-along : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (r : Int Γ) (d : Unchanging-parts (parts A B) r) (b : Tm (Γ ▷I) A) →
  b [ pF {r = r} ↑I ] refl ≡ b [ (pF {r = r} ∘ pI) ,I start ] first-unchanging A B r d → Unchanging (B [ along A b ]T) r
unchanging-along A B r d b e = second-at d (b [ pF ↑I ] refl) (b [ (pF ∘ pI) ,I start ] refl) e

-- The type of the result stays the same where the line does, because the argument does.
opaque
  result-unchanging : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (r : Int Γ) (d : Unchanging-parts (parts A B) r) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) →
    Unchanging (B [ along A (carried-back A r (first-unchanging A B r d) a) ]T) r
  result-unchanging {Γ = Γ} {i} A B r d a = unchanging-along A B r d b
    (same-both (a [ pF ∘ pI ] refl) (place qI) (place start) cA (carried-back-stays A r cA a (pF ∘ pI) reached qI) (carried-back-stays A r cA a (pF ∘ pI) reached start))
    where
    cA : Unchanging A r
    cA = first-unchanging A B r d
    b : Tm (Γ ▷I) A
    b = carried-back A r cA a
    reached : r [ pF {r = r} ∘ pI ]I ≡ finish
    reached = cong (_[ pI ]I) (on-face {r = r})
    place : (l : Int (Γ ▷F r ▷I)) → A [ (pF ∘ pI) ,I l ]T ≡ A [ (pF ∘ pI) ,I finish ]T
    place l = place-same (A [ (pF ∘ pI) ↑I ]T) (r [ pF ∘ pI ]I) (unchanging-at {A = A} {r} cA (pF ∘ pI)) reached l finish
