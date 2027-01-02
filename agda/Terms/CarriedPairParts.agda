module Terms.CarriedPairParts where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
import Syntax.Pairs as S
open import Syntax.PairOperations using () renaming (transp-Σ to transp-in-one)
open import Terms.TypesEqual
open import Terms.Larger hiding (reached)
open import Terms.TwoUniverses
open import Terms.LargerOperations
open import Terms.CarriedAlong using (along)
open import Terms.CarriedFunctionsApplied using (Parts; parts; Unchanging-parts; first-unchanging; larger-parts; place-same; same-both; unchanging-along; Both; both)
import Terms.CarriedPairs as One

private variable
  k : Nat

-- An element of the type at the start of a line is carried to the place l.
opaque
  forth-unchanging : (A : Ty (Γ ▷I) i) (r : Int Γ) (l : Int Γ) → Unchanging A r → Unchanging (A [ pI ,I (l [ pI ]I ∩ qI) ]T) (r ∪ opposite l)
  forth-unchanging {Γ = Γ} A r l c = unchanging-both {A = A [ pI ,I (l [ pI ]I ∩ qI) ]T} {r} {opposite l}
    (stays (l [ pF ∘ pI ]I ∩ qI))
    (cong (λ k → A [ (pF ∘ pI) ,I (opposite (k [ pI ]I) ∩ qI) ]T) (on-face {r = opposite l}))
    where
    stays : (k : Int (Γ ▷F r ▷I)) → A [ (pF ∘ pI) ,I k ]T ≡ A [ (pF ∘ pI) ,I start ]T
    stays k = cong (_[ ((pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r})) ,I k ]T) c

  forth-to : (A : Ty (Γ ▷I) i) (r : Int Γ) → Unchanging A r → Tm Γ (A [ ⟨ start ⟩I ]T) → (l : Int Γ) → D ≡ A [ ⟨ l ⟩I ]T → Tm Γ D
  forth-to A r c a l d = transp (A [ pI ,I (l [ pI ]I ∩ qI) ]T) (r ∪ opposite l) (forth-unchanging A r l c) a d

  forth-to[] : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ start ⟩I ]T)) (l : Int Γ) {D : Ty Γ i} (d : D ≡ A [ ⟨ l ⟩I ]T) (σ : Sub Δ Γ) {X : Ty Δ i} (e : X ≡ D [ σ ]T) →
    forth-to A r c a l d [ σ ] e ≡ forth-to (A [ σ ↑I ]T) (r [ σ ]I) (unchanging-at {A = A} {r} c σ) (a [ σ ] refl) (l [ σ ]I) (trans e (cong (_[ σ ]T) d))
  forth-to[] A r c a l d σ e = refl

  forth-to-start : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ start ⟩I ]T)) {D : Ty Γ i} (d : D ≡ A [ ⟨ start ⟩I ]T) → forth-to A r c a start d ≡ a [ id ] d
  forth-to-start A r c a d = refl
{-# REWRITE forth-to[] forth-to-start #-}

carried-forth : (A : Ty (Γ ▷I) i) (r : Int Γ) → Unchanging A r → Tm Γ (A [ ⟨ start ⟩I ]T) → Tm (Γ ▷I) A
carried-forth A r c a = forth-to (A [ pI ↑I ]T) (r [ pI ]I) (unchanging-at {A = A} {r} c pI) (a [ pI ] refl) qI refl

opaque
  unfolding forth-to

  -- At the finish this is what carrying gives.
  forth-to-finish : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ start ⟩I ]T)) → forth-to A r c a finish refl ≡ transp A r c a refl
  forth-to-finish A r c a = refl

  forth-to-larger : (e : i ≤ k) (A : Ty (Γ ▷I) i) (r : Int Γ) (c' : Unchanging (in-larger e A) r) (c : Unchanging A r) (a : Tm Γ (in-larger e A [ ⟨ start ⟩I ]T)) (l : Int Γ) →
    forth-to (in-larger e A) r c' a l refl ≡ put-in {A = A [ ⟨ l ⟩I ]T} e (forth-to A r c (take-out {A = A [ ⟨ start ⟩I ]T} e a refl refl) l refl) refl
  forth-to-larger e A r c' c a l = transp-in-larger e (A [ pI ,I (l [ pI ]I ∩ qI) ]T) (r ∪ opposite l) (forth-unchanging (in-larger e A) r l c') (forth-unchanging A r l c) a

  forth-to-stays : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ start ⟩I ]T)) (l : Int Γ) (f : r ≡ finish) → forth-to A r c a l refl ≡ a [ id ] place-same A r c f l start
  forth-to-stays A r c a l f = transp-reached {A = A [ pI ,I (l [ pI ]I ∩ qI) ]T} {r = r ∪ opposite l} {c = forth-unchanging A r l c} {t = a} {d = refl} (cong (_∪ opposite l) f)

carried-forth-stays : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ start ⟩I ]T)) (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) (l : Int Δ) →
  carried-forth A r c a [ σ ,I l ] refl ≡ a [ σ ] place-same (A [ σ ↑I ]T) (r [ σ ]I) (unchanging-at {A = A} {r} c σ) f l start
carried-forth-stays A r c a σ f l = forth-to-stays (A [ σ ↑I ]T) (r [ σ ]I) (unchanging-at {A = A} {r} c σ) (a [ σ ] refl) l f

-- The type of the second part stays the same where the line does, because the first part does.
opaque
  second-unchanging : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (r : Int Γ) (d : Unchanging-parts (parts A B) r) (a : Tm Γ (A [ ⟨ start ⟩I ]T)) →
    Unchanging (B [ along A (carried-forth A r (first-unchanging A B r d) a) ]T) r
  second-unchanging {Γ = Γ} {i} A B r d a = unchanging-along A B r d b
    (same-both (a [ pF ∘ pI ] refl) (place qI) (place start) cA (carried-forth-stays A r cA a (pF ∘ pI) f qI) (carried-forth-stays A r cA a (pF ∘ pI) f start))
    where
    cA : Unchanging A r
    cA = first-unchanging A B r d
    b : Tm (Γ ▷I) A
    b = carried-forth A r cA a
    f : r [ pF {r = r} ∘ pI ]I ≡ finish
    f = cong (_[ pI ]I) (on-face {r = r})
    place : (l : Int (Γ ▷F r ▷I)) → A [ (pF ∘ pI) ,I l ]T ≡ A [ (pF ∘ pI) ,I start ]T
    place l = place-same (A [ (pF ∘ pI) ↑I ]T) (r [ pF ∘ pI ]I) (unchanging-at {A = A} {r} cA (pF ∘ pI)) f l start

-- What a pair of the language is carried to, when b is what its first part is carried to
module In-one {Γ : Con} (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) i) (r : Int Γ) (t : Tm Γ (S.Σ A B [ ⟨ start ⟩I ]T)) where
  front : Tm Γ (A [ ⟨ start ⟩I ]T)
  front = S.part₁ {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} t refl refl

  joined : (b : Tm (Γ ▷I) A) → Unchanging (B [ along A b ]T) r → B [ along A b ∘ ⟨ start ⟩I ]T ≡ B [ ⟨ start ⟩I ↑ ]T [ ⟨ front ⟩ ]T → Tm Γ (S.Σ A B [ ⟨ finish ⟩I ]T)
  joined b u h = S.pair {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ↑ ]T} (b [ ⟨ finish ⟩I ] refl)
    (transp (B [ along A b ]T) r u (S.part₂ {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} t refl h) refl) refl

  record Carried-to (g : Tm Γ (S.Σ A B [ ⟨ finish ⟩I ]T)) (b : Tm (Γ ▷I) A) : Prop where
    constructor carried-to
    field
      result : ∀ u h → g ≡ joined b u h

  replaced : ∀ {g} b b' → b ≡ b' → Carried-to g b → Carried-to g b'
  replaced b _ refl m = m

  module _ (c : Unchanging (S.Σ A B) r) (c₂ : Unchanging₂ (family A B) r) (cA : Unchanging A r) where
    private module O = One.Carry-pair (family A B) r c₂ t

    opaque
      unfolding forth-to

      same-forth : O.forth ≡ carried-forth A r cA front
      same-forth = refl

    given : Carried-to (transp (S.Σ A B) r c t refl) O.forth
    given .Carried-to.result u h = transp-in-one (family A B) r c c₂ t

    pair-carried : Carried-to (transp (S.Σ A B) r c t refl) (carried-forth A r cA front)
    pair-carried = replaced O.forth (carried-forth A r cA front) same-forth given

module Carry {Γ : Con} {i j k : Nat} (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : k ≡ larger i j) (r : Int Γ) (t : Tm Γ (Σ A B s [ ⟨ start ⟩I ]T)) where
  front : Tm Γ (A [ ⟨ start ⟩I ]T)
  front = part₁ {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} {s} t refl refl

  joined : (b : Tm (Γ ▷I) A) → Unchanging (B [ along A b ]T) r → B [ along A b ∘ ⟨ start ⟩I ]T ≡ B [ ⟨ start ⟩I ↑ ]T [ ⟨ front ⟩ ]T → Tm Γ (Σ A B s [ ⟨ finish ⟩I ]T)
  joined b u h = pair {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ↑ ]T} {s} (b [ ⟨ finish ⟩I ] refl)
    (transp (B [ along A b ]T) r u (part₂ {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} {s} t refl h) refl) refl

  record Carried-to (g : Tm Γ (Σ A B s [ ⟨ finish ⟩I ]T)) (b : Tm (Γ ▷I) A) : Prop where
    constructor carried-to
    field
      result : ∀ u h → g ≡ joined b u h

  private
    e : i ≤ k
    e = first-fits s
    f : j ≤ k
    f = second-fits s
    A' : Ty (Γ ▷I) k
    A' = in-larger e A
    B' : Ty (Γ ▷I ▷ A') k
    B' = in-larger f (B [ lowered e ]T)

  opaque
    unfolding Σ part₂

    In-larger : Tm Γ (Σ A B s [ ⟨ finish ⟩I ]T) → Tm (Γ ▷I) A → Tm (Γ ▷I) A' → Prop
    In-larger g b b' = Both (b' ≡ put-in {A = A} e b refl) (In-one.Carried-to A' B' r t g b')

    from-larger : ∀ g b b' → In-larger g b b' → Carried-to g b
    from-larger g b _ (both refl m) .Carried-to.result u h = trans
      (m .In-one.Carried-to.result (in-larger-unchanging f {B [ along A b ]T} {r} u) (cong (in-larger f) h))
      (cong (λ v → S.pair {A = A' [ ⟨ finish ⟩I ]T} {B' [ ⟨ finish ⟩I ↑ ]T} (put-in {A = A [ ⟨ finish ⟩I ]T} e (b [ ⟨ finish ⟩I ] refl) refl) v refl)
        (trans (transp-in-larger f (B [ along A b ]T) r (in-larger-unchanging f {B [ along A b ]T} {r} u) u
          (S.part₂ {A = A' [ ⟨ start ⟩I ]T} {B' [ ⟨ start ⟩I ↑ ]T} t refl (cong (in-larger f) h)))
          (cong (λ v → put-in {A = B [ along A b ∘ ⟨ finish ⟩I ]T} f (transp (B [ along A b ]T) r u v refl) refl) at-the-start)))
      where
      at-the-start : take-out {A = B [ along A b ∘ ⟨ start ⟩I ]T} f (S.part₂ {A = A' [ ⟨ start ⟩I ]T} {B' [ ⟨ start ⟩I ↑ ]T} t refl (cong (in-larger f) h)) refl refl ≡
        part₂ {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} {s} t refl h
      at-the-start = at-type h
        where
        at-type : {X : Ty Γ j} (h : X ≡ B [ ⟨ start ⟩I ↑ ]T [ ⟨ front ⟩ ]T) → take-out {A = X} f (S.part₂ {A = A' [ ⟨ start ⟩I ]T} {B' [ ⟨ start ⟩I ↑ ]T} t refl (cong (in-larger f) h)) refl refl ≡
          part₂ {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} {s} t refl h
        at-type refl = refl

  opaque
    unfolding Σ In-larger

    pair-carried : (c : Unchanging (Σ A B s) r) (d : Unchanging-parts (parts A B) r) → Carried-to (transp (Σ A B s) r c t refl) (carried-forth A r (first-unchanging A B r d) front)
    pair-carried c d = from-larger (transp (Σ A B s) r c t refl) (carried-forth A r cA front) (carried-forth A' r cA' (In-one.front A' B' r t))
      (both (forth-to-larger e (A [ pI ↑I ]T) (r [ pI ]I) (unchanging-at {A = A'} {r} cA' pI) (unchanging-at {A = A} {r} cA pI) (In-one.front A' B' r t [ pI ] refl) qI)
        (In-one.pair-carried A' B' r t c (cong (larger-parts e f) d) cA'))
      where
      cA : Unchanging A r
      cA = first-unchanging A B r d
      cA' : Unchanging A' r
      cA' = in-larger-unchanging e {A} {r} cA
