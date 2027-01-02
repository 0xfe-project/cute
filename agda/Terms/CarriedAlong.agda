module Terms.CarriedAlong where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
import Syntax.Functions as S
open import Syntax.FunctionTransport using () renaming (transp-Π to transp-in-one)
open import Terms.TypesEqual
open import Terms.Larger
open import Terms.TwoUniverses
open import Terms.LargerOperations
import Terms.CarriedFunctions as One

private variable
  k : Nat

-- An element of the type at the end of a line is carried back to the place l.
opaque
  back-unchanging : (A : Ty (Γ ▷I) i) (r : Int Γ) (l : Int Γ) → Unchanging A r → Unchanging (A [ pI ,I (l [ pI ]I ∪ opposite qI) ]T) (r ∪ l)
  back-unchanging {Γ = Γ} A r l c = unchanging-both {A = A [ pI ,I (l [ pI ]I ∪ opposite qI) ]T} {r} {l}
    (trans (stays (l [ pF ∘ pI ]I ∪ opposite qI)) (sym (stays finish)))
    (trans (cong (λ k → A [ (pF ∘ pI) ,I (k [ pI ]I ∪ opposite qI) ]T) (on-face {r = l})) (sym (cong (λ k → A [ (pF ∘ pI) ,I (k [ pI ]I ∪ finish) ]T) (on-face {r = l}))))
    where
    stays : (k : Int (Γ ▷F r ▷I)) → A [ (pF ∘ pI) ,I k ]T ≡ A [ (pF ∘ pI) ,I start ]T
    stays k = cong (_[ ((pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r})) ,I k ]T) c

  back-to : (A : Ty (Γ ▷I) i) (r : Int Γ) → Unchanging A r → Tm Γ (A [ ⟨ finish ⟩I ]T) → (l : Int Γ) → D ≡ A [ ⟨ l ⟩I ]T → Tm Γ D
  back-to A r c a l d = transp (A [ pI ,I (l [ pI ]I ∪ opposite qI) ]T) (r ∪ l) (back-unchanging A r l c) a d

  back-to[] : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) (l : Int Γ) {D : Ty Γ i} (d : D ≡ A [ ⟨ l ⟩I ]T) (σ : Sub Δ Γ) {X : Ty Δ i} (e : X ≡ D [ σ ]T) →
    back-to A r c a l d [ σ ] e ≡ back-to (A [ σ ↑I ]T) (r [ σ ]I) (unchanging-at {A = A} {r} c σ) (a [ σ ] refl) (l [ σ ]I) (trans e (cong (_[ σ ]T) d))
  back-to[] A r c a l d σ e = refl

  back-to-finish : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) {D : Ty Γ i} (d : D ≡ A [ ⟨ finish ⟩I ]T) → back-to A r c a finish d ≡ a [ id ] d
  back-to-finish A r c a d = refl
{-# REWRITE back-to[] back-to-finish #-}

carried-back : (A : Ty (Γ ▷I) i) (r : Int Γ) → Unchanging A r → Tm Γ (A [ ⟨ finish ⟩I ]T) → Tm (Γ ▷I) A
carried-back A r c a = back-to (A [ pI ↑I ]T) (r [ pI ]I) (unchanging-at {A = A} {r} c pI) (a [ pI ] refl) qI refl

along : (A : Ty (Γ ▷I) i) → Tm (Γ ▷I) A → Sub (Γ ▷I) (Γ ▷I ▷ A)
along A b = id , b [ refl ]

-- Applying a function that was carried along a line is applying the function itself to the argument carried back, and carrying the result.
module In-one (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) i) (r : Int Γ) (t : Tm Γ (S.Π A B [ ⟨ start ⟩I ]T)) where
  A₁ = A [ ⟨ finish ⟩I ]T

  whole : (b : Tm (Γ ▷ A₁ ▷I) (A [ p ↑I ]T)) → Unchanging (B [ _,_[_] {A = A} (p ↑I) b refl ]T) (r [ p ]I) →
    B [ ⟨ finish ⟩I ↑ ]T ≡ B [ _,_[_] {A = A} (p ,I finish) (b [ ⟨ finish ⟩I ] refl) refl ]T → Tm Γ (S.Π A B [ ⟨ finish ⟩I ]T)
  whole b c h = S.lam {A = A₁} {B [ ⟨ finish ⟩I ↑ ]T} (transp (B [ _,_[_] {A = A} (p ↑I) b refl ]T) (r [ p ]I) c
    (S.app {A = A [ p ,I start ]T} {B [ (p ,I start) ↑ ]T} (t [ p ] refl) refl (b [ ⟨ start ⟩I ] refl) refl) h) refl

  applied : (b : Tm (Γ ▷I) A) → Unchanging (B [ along A b ]T) r → (a : Tm Γ A₁) → B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T ≡ B [ along A b ∘ ⟨ finish ⟩I ]T → Tm Γ (B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T)
  applied b u a h = transp (B [ along A b ]T) r u (S.app {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} t refl (b [ ⟨ start ⟩I ] refl) refl) h

  whole-applied : ∀ b c h a u h' → S.app {A = A₁} {B [ ⟨ finish ⟩I ↑ ]T} (whole b c h) refl a refl ≡ applied (b [ ⟨ a ⟩ ↑I ] refl) u a h'
  whole-applied b c h a u h' = refl

  record Applied-to (f : Tm Γ (S.Π A B [ ⟨ finish ⟩I ]T)) (a : Tm Γ A₁) (d : Tm (Γ ▷I) A) : Prop where
    constructor applied-to
    field
      result : ∀ u h → S.app {A = A₁} {B [ ⟨ finish ⟩I ↑ ]T} f refl a refl ≡ applied d u a h
  open Applied-to public

  from-back : ∀ f b c h → f ≡ whole b c h → ∀ b' → b ≡ b' → ∀ a d → b' [ ⟨ a ⟩ ↑I ] refl ≡ d → Applied-to f a d
  from-back f b c h refl b' refl a d refl .result u h' = whole-applied b c h a u h'

-- Carrying is moved along a substitution.
carried-at : (L : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging L r) (t : Tm Γ (L [ ⟨ start ⟩I ]T)) (σ : Sub Δ Γ) (L' : Ty (Δ ▷I) i) (r' : Int Δ) (c' : Unchanging L' r') (t' : Tm Δ (L' [ ⟨ start ⟩I ]T))
  (l : L [ σ ↑I ]T ≡ L') → r [ σ ]I ≡ r' → t [ σ ] sym (cong (_[ ⟨ start ⟩I ]T) l) ≡ t' → transp L r c t refl [ σ ] sym (cong (_[ ⟨ finish ⟩I ]T) l) ≡ transp L' r' c' t' refl
carried-at L r c t σ _ _ c' _ refl refl refl = refl

-- The argument of a function in the context of the function, taken at one element
module Back (A : Ty (Γ ▷I) i) (r : Int Γ) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) where
  A₁ : Ty Γ _
  A₁ = A [ ⟨ finish ⟩I ]T

  inner : Ty (Γ ▷ A₁ ▷I ▷I) _
  inner = A [ (p ∘ pI ∘ pI) ,I (qI [ pI ]I ∪ opposite qI) ]T

  outer : Ty (Γ ▷I ▷I) _
  outer = A [ (pI ∘ pI) ,I (qI [ pI ]I ∪ opposite qI) ]T

  argument : Tm (Γ ▷ A₁ ▷I) (inner [ ⟨ start ⟩I ]T)
  argument = q refl [ pI ] refl

  same-type : inner [ ⟨ a ⟩ ↑I ↑I ]T ≡ outer
  same-type = refl

  same-face : (r [ p ∘ pI ]I ∪ qI) [ ⟨ a ⟩ ↑I ]I ≡ r [ pI ]I ∪ qI
  same-face = refl

  same-argument : argument [ ⟨ a ⟩ ↑I ] refl ≡ a [ pI ] refl
  same-argument = refl

  opaque
    back : Unchanging inner (r [ p ∘ pI ]I ∪ qI) → Tm (Γ ▷ A₁ ▷I) (A [ p ↑I ]T)
    back c = transp inner (r [ p ∘ pI ]I ∪ qI) c argument refl

  opaque
    unfolding back-to back

    at-one : ∀ c (c' : Unchanging A r) → back c [ ⟨ a ⟩ ↑I ] refl ≡ carried-back A r c' a
    at-one c c' = carried-at inner (r [ p ∘ pI ]I ∪ qI) c argument (⟨ a ⟩ ↑I) outer (r [ pI ]I ∪ qI) (back-unchanging (A [ pI ↑I ]T) (r [ pI ]I) qI (unchanging-at {A = A} {r} c' pI)) (a [ pI ] refl) same-type same-face same-argument

module One-step {Γ : Con} (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) i) (r : Int Γ) (c₂ : Unchanging₂ (family A B) r) where
  module O = One.Carry-function (family A B) r c₂

  opaque
    unfolding Back.back

    same-back : ∀ a → O.back ≡ Back.back A r a O.back-unchanging
    same-back a = refl

  given : ∀ t → O.carried t ≡ In-one.whole A B r t O.back O.result-unchanging (cong (B [_]T) (sym O.line-finish))
  given t = refl

module Two-step {Γ : Con} (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) i) (r : Int Γ) (c : Unchanging (S.Π A B) r) (c₂ : Unchanging₂ (family A B) r) (cA : Unchanging A r)
    (t : Tm Γ (S.Π A B [ ⟨ start ⟩I ]T)) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) where
  open One-step A B r c₂

  f : Tm Γ (S.Π A B [ ⟨ finish ⟩I ]T)
  f = transp (S.Π A B) r c t refl

  e₁ : f ≡ O.carried t
  e₁ = transp-in-one (family A B) r c c₂ t

  e₂ : f ≡ In-one.whole A B r t O.back O.result-unchanging (cong (B [_]T) (sym O.line-finish))
  e₂ = trans e₁ (given t)

  for-back : ∀ b → O.back ≡ b → ∀ d → b [ ⟨ a ⟩ ↑I ] refl ≡ d → In-one.Applied-to A B r t f a d
  for-back b e = In-one.from-back A B r t f O.back O.result-unchanging (cong (B [_]T) (sym O.line-finish)) e₂ b e a

  for-carried : In-one.Applied-to A B r t f a (carried-back A r cA a)
  for-carried = for-back (Back.back A r a O.back-unchanging) (same-back a) (carried-back A r cA a) (Back.at-one A r a O.back-unchanging cA)
