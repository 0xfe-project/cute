module Terms.Univalence where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Syntax.Universes
open import Syntax.Kan
open import Syntax.Glued
open import Terms.Faces
open import Terms.TypesEqual
open import Terms.Equivalences
open import Terms.Gluing

-- The function that gives back its argument
same-function : (B : Ty Γ i) → Tm Γ (Arrow B B)
same-function B = lam {A = B} {B [ p ]T} (q refl) refl

-- An element with a path to y
to : (B : Ty Γ i) → Tm Γ B → Ty (Γ ▷ B) i
to B y = Path (B [ p ∘ pI ]T) (q refl) (y [ p ] refl)

opaque
  Near : (B : Ty Γ i) → Tm Γ B → Ty Γ i
  Near B y = Σ B (to B y)

  Near[] : {B : Ty Γ i} {y : Tm Γ B} {σ : Sub Δ Γ} → Near B y [ σ ]T ≡ Near (B [ σ ]T) (y [ σ ] refl)
  Near[] = refl

  itself : (B : Ty Γ i) (y : Tm Γ B) → Tm Γ (Near B y)
  itself B y = pair {A = B} {to B y} y (along {A = B [ pI ]T} {y} {y} (y [ pI ] refl) refl refl refl) refl
{-# REWRITE Near[] #-}

opaque
  unfolding itself

  itself[] : (B : Ty Γ i) (y : Tm Γ B) (σ : Sub Δ Γ) → itself B y [ σ ] refl ≡ itself (B [ σ ]T) (y [ σ ] refl)
  itself[] B y σ = refl

-- The element, and the path from it to y at a place
opaque
  from : (B : Ty Γ i) (y : Tm Γ B) → Tm Γ (Σ B (to B y)) → D ≡ B → Tm Γ D
  from B y z d = part₁ {A = B} {to B y} z refl d

  from[] : {B D : Ty Γ i} {y : Tm Γ B} {z : Tm Γ (Σ B (to B y))} {d : D ≡ B} {σ : Sub Δ Γ} {X : Ty Δ i} {e : X ≡ D [ σ ]T} →
    from B y z d [ σ ] e ≡ from (B [ σ ]T) (y [ σ ] refl) (z [ σ ] refl) (trans e (cong (_[ σ ]T) d))
  from[] = refl

  on-way : (B : Ty Γ i) (y : Tm Γ B) → Tm Γ (Σ B (to B y)) → Int Γ → D ≡ B → Tm Γ D
  on-way B y z k d = point {A = B [ pI ]T} {from B y z refl} {y} (part₂ {A = B} {to B y} z refl refl) refl k d

  on-way[] : {B D : Ty Γ i} {y : Tm Γ B} {z : Tm Γ (Σ B (to B y))} {k : Int Γ} {d : D ≡ B} {σ : Sub Δ Γ} {X : Ty Δ i} {e : X ≡ D [ σ ]T} →
    on-way B y z k d [ σ ] e ≡ on-way (B [ σ ]T) (y [ σ ] refl) (z [ σ ] refl) (k [ σ ]I) (trans e (cong (_[ σ ]T) d))
  on-way[] = refl

  on-way-start : {B D : Ty Γ i} {y : Tm Γ B} {z : Tm Γ (Σ B (to B y))} {d : D ≡ B} → on-way B y z start d ≡ from B y z d
  on-way-start = refl

  on-way-finish : {B D : Ty Γ i} {y : Tm Γ B} {z : Tm Γ (Σ B (to B y))} {d : D ≡ B} → on-way B y z finish d ≡ y [ id ] d
  on-way-finish = refl
{-# REWRITE from[] on-way[] on-way-start on-way-finish #-}

opaque
  unfolding on-way

  together : (B : Ty Γ i) (y : Tm Γ B) (z : Tm Γ (Σ B (to B y))) →
    pair {A = B} {to B y} (from B y z refl) (along {A = B [ pI ]T} {from B y z refl} {y} (on-way (B [ pI ]T) (y [ pI ] refl) (z [ pI ] refl) qI refl) refl refl refl) refl ≡ z
  together B y z = trans (cong (λ v → pair {A = B} {to B y} (from B y z refl) v refl) (Pathη {A = B [ pI ]T} {from B y z refl} {y} {part₂ {A = B} {to B y} z refl refl})) (pair-parts {A = B} {to B y} {z})

-- Each of these elements is y itself, up to a path.
opaque
  unfolding itself

  shortened : (B : Ty Γ i) (y : Tm Γ B) → Tm Γ (Near B y) → Int Γ → Tm Γ (Near B y)
  shortened B y z k = pair {A = B} {to B y} (on-way B y z (opposite k) refl)
    (along {A = B [ pI ]T} {on-way B y z (opposite k) refl} {y} (on-way (B [ pI ]T) (y [ pI ] refl) (z [ pI ] refl) (opposite (k [ pI ]I) ∪ qI) refl) refl refl refl) refl

  shortened[] : (B : Ty Γ i) (y : Tm Γ B) (z : Tm Γ (Near B y)) (k : Int Γ) (σ : Sub Δ Γ) →
    shortened B y z k [ σ ] refl ≡ shortened (B [ σ ]T) (y [ σ ] refl) (z [ σ ] refl) (k [ σ ]I)
  shortened[] B y z k σ = refl

  shortened-start : (B : Ty Γ i) (y : Tm Γ B) (z : Tm Γ (Near B y)) → shortened B y z start ≡ itself B y
  shortened-start B y z = refl

  shortened-finish : (B : Ty Γ i) (y : Tm Γ B) (z : Tm Γ (Near B y)) → shortened B y z finish ≡ z
  shortened-finish B y z = together B y z

to-itself : (B : Ty Γ i) (y : Tm Γ B) (z c : Tm Γ (Near B y)) → itself B y ≡ c → Tm Γ (Path (Near B y [ pI ]T) c z)
to-itself B y z c e = along {A = Near B y [ pI ]T} {c} {z} (shortened (B [ pI ]T) (y [ pI ] refl) (z [ pI ] refl) qI)
  (trans (shortened[] (B [ pI ]T) (y [ pI ] refl) (z [ pI ] refl) qI ⟨ start ⟩I) (trans (shortened-start B y z) e)) (trans (shortened[] (B [ pI ]T) (y [ pI ] refl) (z [ pI ] refl) qI ⟨ finish ⟩I) (shortened-finish B y z)) refl
Others : (F : Ty Γ i) → Ty (Γ ▷ F) i
Others F = Π (F [ p ]T) (Path (F [ p ∘ p ∘ pI ]T) (q refl [ p ] refl) (q refl))

single : (B : Ty Γ i) (y : Tm Γ B) → Tm Γ (Σ (Near B y) (Others (Near B y)))
single B y = pair {A = Near B y} {Others (Near B y)} (itself B y)
  (lam {A = Near B y} {Path (Near B y [ p ∘ pI ]T) (itself B y [ p ] refl) (q refl)} (to-itself (B [ p ]T) (y [ p ] refl) (q refl) (itself B y [ p ] refl) (sym (itself[] B y p))) refl) refl
-- So the function is an equivalence.
opaque
  unfolding Near Fibre

  near-is : (B : Ty Γ i) (y : Tm Γ B) → Fibre B B (same-function B) y ≡ Near B y
  near-is B y = refl

proven-is : (B : Ty Γ i) → Proven B B (same-function B) ≡ Π B (Σ (Near (B [ p ]T) (q refl)) (Others (Near (B [ p ]T) (q refl))))
proven-is B = trans (Proven-is B B (same-function B)) (cong (Π B) (trans (Single-is (Fibre (B [ p ]T) (B [ p ]T) (same-function (B [ p ]T)) (q refl))) (cong (λ F → Σ F (Others F)) (near-is (B [ p ]T) (q refl)))))

same-proven : (B : Ty Γ i) → Tm Γ (Proven B B (same-function B))
same-proven B = lam {A = B} {Σ (Near (B [ p ]T) (q refl)) (Others (Near (B [ p ]T) (q refl)))} (single (B [ p ]T) (q refl)) (proven-is B)
opaque
  unfolding Equivalence map-to

  same-equivalence : (B : Ty Γ i) → Tm Γ (Equivalence B B)
  same-equivalence B = pair {A = Arrow B B} {Proven (B [ p ]T) (B [ p ]T) (q refl)} (same-function B) (same-proven B) refl

  map-of-same : (B : Ty Γ i) → map-of (same-equivalence B) ≡ same-function B
  map-of-same B = refl

-- An equivalence gives a line of types from A to B. It is B, glued at the start to A along the equivalence and at the finish to B itself.
module _ {Γ : Con} {i : Nat} (A B : Ty Γ i) (e : Tm Γ (Equivalence A B)) where
  both-ends : Int (Γ ▷I)
  both-ends = opposite qI ∪ qI

  ends-apart : start ≡ finish {Γ ▷I ▷F both-ends ▷F opposite (qI [ pF ]I) ▷F qI [ pF ∘ pF ]I}
  ends-apart = trans (sym (cong (λ k → opposite (k [ pF ]I)) at-start)) on-face
    where
    at-start : opposite (qI [ pF ∘ pF ]I) ≡ finish {Γ ▷I ▷F both-ends ▷F opposite (qI [ pF ]I)}
    at-start = on-face

  given-code : Tm (Γ ▷I ▷F both-ends) (U i)
  given-code = split {A = U i} {opposite (qI [ pF ]I)} {qI [ pF ]I} on-face (code (A [ pI ∘ pF ∘ pF ]T) refl) (code (B [ pI ∘ pF ∘ pF ]T) refl) (all-equal ends-apart _ _) refl

  given-type : Ty (Γ ▷I ▷F both-ends) i
  given-type = El given-code
  given-first : given-type [ pF {r = opposite (qI [ pF ]I)} ]T ≡ A [ pI ∘ pF ∘ pF ]T
  given-first = cong El (on-first {A = U i} {opposite (qI [ pF ]I)} {qI [ pF ]I} {on-face} {code (A [ pI ∘ pF ∘ pF ]T) refl} {code (B [ pI ∘ pF ∘ pF ]T) refl} {all-equal ends-apart _ _})

  given-second : given-type [ pF {r = qI [ pF ]I} ]T ≡ B [ pI ∘ pF ∘ pF ]T
  given-second = cong El (on-second {A = U i} {opposite (qI [ pF ]I)} {qI [ pF ]I} {on-face} {code (A [ pI ∘ pF ∘ pF ]T) refl} {code (B [ pI ∘ pF ∘ pF ]T) refl} {all-equal ends-apart _ _})
  given-equivalence : Tm (Γ ▷I ▷F both-ends) (Equivalence given-type (B [ pI ∘ pF ]T))
  given-equivalence = split {A = Equivalence given-type (B [ pI ∘ pF ]T)} {opposite (qI [ pF ]I)} {qI [ pF ]I} on-face
    (e [ pI ∘ pF ∘ pF ] cong (λ T → Equivalence T (B [ pI ∘ pF ∘ pF ]T)) given-first)
    (same-equivalence B [ pI ∘ pF ∘ pF ] cong (λ T → Equivalence T (B [ pI ∘ pF ∘ pF ]T)) given-second)
    (all-equal ends-apart _ _) refl
  glue-line : Gluing (Γ ▷I) i
  glue-line = given-by both-ends given-type (B [ pI ]T) given-equivalence

  glued-line : Ty (Γ ▷I) i
  glued-line = Glue both-ends given-type (B [ pI ]T) given-equivalence

  line-start : glued-line [ ⟨ start ⟩I ]T ≡ A
  line-start = Glued-reached (given-by both-ends given-type (B [ pI ]T) given-equivalence [ ⟨ start ⟩I ]ᴳ) refl

  line-finish : glued-line [ ⟨ finish ⟩I ]T ≡ B
  line-finish = Glued-reached (given-by both-ends given-type (B [ pI ]T) given-equivalence [ ⟨ finish ⟩I ]ᴳ) refl

  univalence : Tm Γ (Path (U i) (code A refl) (code B refl))
  univalence = along {A = U i} (code glued-line refl) (cong (λ T → code T refl) line-start) (cong (λ T → code T refl) line-finish) refl

  -- An element of A, carried along the line
  carried : Tm Γ A → Tm Γ B
  carried a = transp glued-line start (unchanging-nowhere {A = glued-line}) (a [ id ] line-start) (sym line-finish)

-- An element that is carried along a part of a line, from the start up to a place that moves from the finish to the start
module _ {Γ : Con} {i : Nat} (L : Ty (Γ ▷I) i) (a : Tm Γ (L [ ⟨ start ⟩I ]T)) where
  shorter : Ty (Γ ▷I ▷I) i
  shorter = L [ (pI ∘ pI) ,I (opposite (qI [ pI ]I) ∩ qI) ]T

  shorter-stays : Unchanging shorter qI
  shorter-stays = cong (λ k → L [ (pI ∘ pF ∘ pI) ,I (opposite (k [ pI ]I) ∩ qI) ]T) (on-face {r = qI})

  opaque
    partly : Tm (Γ ▷I) (L [ pI ,I opposite qI ]T)
    partly = transp shorter qI shorter-stays (a [ pI ] refl) refl

    partly-start : partly [ ⟨ start ⟩I ] refl ≡ transp L start (unchanging-nowhere {A = L}) a refl
    partly-start = refl

    partly-finish : partly [ ⟨ finish ⟩I ] refl ≡ a
    partly-finish = refl

-- Where the face is reached, ungluing is applying the map.
unglue-there : (g : Gluing Γ i) (t : Tm Γ (Glued g)) (f : face g ≡ finish) →
  unglue {g = g} t refl refl ≡ call (map g [ _,F_ {r = face g} id f ] refl) (t [ id ] sym (Glued-reached g f))
unglue-there g t f = sym (cong (λ (v : Tm (_ ▷F face g) (under g [ pF ]T)) → v [ _,F_ {r = face g} id f ] refl) (unglue-reached g t))
-- An element is carried along a line of glued types whose face is reached at both ends. Ungluing it on the way gives a path below.
module _ {Γ : Con} {i : Nat} (g : Gluing (Γ ▷I) i) (a : Tm Γ (Glued g [ ⟨ start ⟩I ]T)) where
  below : Tm (Γ ▷I) (under g [ pI ,I opposite qI ]T)
  below = unglue {g = g [ pI ,I opposite qI ]ᴳ} (partly (Glued g) a) refl refl
  there : (k : Int Γ) → face g [ ⟨ k ⟩I ]I ≡ finish → Tm Γ (Glued g [ ⟨ k ⟩I ]T) → Tm Γ (under g [ ⟨ k ⟩I ]T)
  there k f t = call (map g [ _,F_ {r = face g} ⟨ k ⟩I f ] refl) (t [ id ] sym (Glued-reached (g [ ⟨ k ⟩I ]ᴳ) f))
  below-start : (f : face g [ ⟨ finish ⟩I ]I ≡ finish) → below [ ⟨ start ⟩I ] refl ≡ there finish f (transp (Glued g) start (unchanging-nowhere {A = Glued g}) a refl)
  below-start f = trans (unglue-there (g [ ⟨ finish ⟩I ]ᴳ) (partly (Glued g) a [ ⟨ start ⟩I ] refl) f) (cong (there finish f) (partly-start (Glued g) a))
  below-finish : (f : face g [ ⟨ start ⟩I ]I ≡ finish) → below [ ⟨ finish ⟩I ] refl ≡ there start f a
  below-finish f = trans (unglue-there (g [ ⟨ start ⟩I ]ᴳ) (partly (Glued g) a [ ⟨ finish ⟩I ] refl) f) (cong (there start f) (partly-finish (Glued g) a))

module _ {Γ : Con} {i : Nat} (A B : Ty Γ i) (e : Tm Γ (Equivalence A B)) where
  private
    g : Gluing (Γ ▷I) i
    g = glue-line A B e

  map-start : map g [ _,F_ {r = face g} ⟨ start ⟩I refl ] refl ≡ map-of e
  map-start = refl
  map-finish : map g [ _,F_ {r = face g} ⟨ finish ⟩I refl ] refl ≡ same-function B
  map-finish = map-of-same B
  module _ (a : Tm Γ A) where
    private
      a-there : Tm Γ (Glued g [ ⟨ start ⟩I ]T)
      a-there = a [ id ] line-start A B e
    at-the-finish : there g a-there finish refl (transp (Glued g) start (unchanging-nowhere {A = Glued g}) a-there refl) ≡ carried A B e a
    at-the-finish = cong (λ f → call {T = B} {B} f (carried A B e a)) map-finish
    at-the-start : there g a-there start refl a-there ≡ call (map-of e) a
    at-the-start = refl
    -- Carrying an element along the line that an equivalence gives is applying the equivalence, up to a path.
    univalence-computes : Tm Γ (Path (B [ pI ]T) (carried A B e a) (call (map-of e) a))
    univalence-computes = along {A = B [ pI ]T} {carried A B e a} {call (map-of e) a} (below g a-there)
      (trans (below-start g a-there refl) at-the-finish) (trans (below-finish g a-there refl) at-the-start) refl
