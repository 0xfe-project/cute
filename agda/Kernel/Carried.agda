module Kernel.Carried where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Universes
open import Syntax.Glued using (transp-U)
open import Syntax.Kan
open import Terms.Larger using (larger; known; Same; same)
open import Terms.TwoUniverses using (Π; lam; app; Πη; Σ; pair; part₁; part₂)
open import Terms.CarriedAlong using (along; back-to; back-unchanging; carried-back)
import Terms.CarriedFunctionsApplied as Functions
import Terms.CarriedPairParts as Pairs
open import Terms.CarriedFunctionsApplied using (Parts; parts; Unchanging-parts; first-unchanging)
open import Terms.CarriedPairParts using (forth-to; forth-unchanging; carried-forth)
open import Kernel.Worlds
open import Kernel.Meanings

private variable
  k : Nat

-- Two types that are the same entry are the same type.
data Seen-as {Γ : Con} (A : Ty Γ i) : Ty Γ j → Set where
  same : Seen-as A A

seen-as : {A : Ty Γ i} {B : Ty Γ j} → type A ≡ type B → Seen-as A B
seen-as e = by (known (less (same-size e))) e
  where
  less : ∀ {m n} → suc m ≡ suc n → m ≡ n
  less refl = refl
  by : {A : Ty Γ i} {B : Ty Γ j} → Same i j → type A ≡ type B → Seen-as A B
  by {A = A} same e = carry₀ (λ B _ → Seen-as A B) same (cong El (same-term e))

-- What an element is carried to along a line of types
carried-to : (A : Ty (Γ ▷I) i) (m : Int Γ) → Unchanging A m → Tm Γ (A [ ⟨ start ⟩I ]T) → Entry Γ
carried-to A m c t = element (A [ ⟨ finish ⟩I ]T) (transp A m c t refl)

retyped : {A B : Ty Γ i} (t : Tm Γ A) (e : B ≡ A) → element A t ≡ element B (t [ id ] e)
retyped t refl = refl

-- Where the line stays the same, an element is carried to itself.
carried-nowhere : (A : Ty (Γ ▷I) i) (m : Int Γ) (c : Unchanging A m) (t : Tm Γ (A [ ⟨ start ⟩I ]T)) → m ≡ finish → element (A [ ⟨ start ⟩I ]T) t ≡ carried-to A m c t
carried-nowhere A m c t f = trans (retyped t (unchanged {A = A} {m} c f)) (cong (element (A [ ⟨ finish ⟩I ]T)) (sym (transp-reached {A = A} {m} {c} {t} f)))

carried-in-universe : (m : Int Γ) (c : Unchanging (U i) m) (t : Tm Γ (U i)) → element (U i) t ≡ carried-to (U i) m c t
carried-in-universe m c t = cong (element (U _)) (sym (transp-U m c t refl))

carried-seen-in-universe : ∀ {n} {A : Ty (Γ ▷I) i} → Seen-as A (U n) → (m : Int Γ) (c : Unchanging A m) (t : Tm Γ (A [ ⟨ start ⟩I ]T)) → element (A [ ⟨ start ⟩I ]T) t ≡ carried-to A m c t
carried-seen-in-universe same m c t = carried-in-universe m c t

opaque
  unfolding carried-body

  carried-body-is : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : k ≡ larger i j) (m : Int Γ) (c : Unchanging (Π A B s) m) (t : Tm Γ (Π A B s [ ⟨ start ⟩I ]T)) →
    carried-body A B s m c t ≡ body (A [ ⟨ finish ⟩I ]T) (element (B [ ⟨ finish ⟩I ↑ ]T) (app {A = A [ ⟨ finish ⟩I ∘ p ]T} {B [ (⟨ finish ⟩I ∘ p) ↑ ]T} {s} (transp (Π A B s) m c t refl [ p ] refl) refl (q refl) refl))
  carried-body-is A B s m c t = refl

-- A carried function at one argument
applied-at : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : k ≡ larger i j) (m : Int Γ) → Unchanging (Π A B s) m → Tm Γ (Π A B s [ ⟨ start ⟩I ]T) → Tm Γ (A [ ⟨ finish ⟩I ]T) → Entry Γ
applied-at A B s m c t a = element (B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T) (app {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ↑ ]T} {s} (transp (Π A B s) m c t refl) refl a refl)

carried-applied : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : k ≡ larger i j) (m : Int Γ) (c : Unchanging (Π A B s) m) (d : Unchanging-parts (parts A B) m) (t : Tm Γ (Π A B s [ ⟨ start ⟩I ]T)) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) →
  applied-at A B s m c t a ≡ carried-to (B [ along A (carried-back A m (first-unchanging A B m d) a) ]T) m (Functions.result-unchanging A B m d a)
    (app {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} {s} t refl (carried-back A m (first-unchanging A B m d) a [ ⟨ start ⟩I ] refl) refl)
carried-applied A B s m c d t a = cong (element (B [ ⟨ finish ⟩I ↑ ]T [ ⟨ a ⟩ ]T)) (Functions.Carry.Carried-to.result (Functions.Carry.function-carried A B s m t c d a) (Functions.result-unchanging A B m d a) refl)

-- A carried function is what it gives for each argument.
carried-function : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : k ≡ larger i j) (m : Int Γ) (c : Unchanging (Π A B s) m) (t : Tm Γ (Π A B s [ ⟨ start ⟩I ]T)) →
  carried-to (Π A B s) m c t ≡ element (Π A B s [ ⟨ finish ⟩I ]T) (lam {B = B [ ⟨ finish ⟩I ↑ ]T} {s} (app {A = A [ ⟨ finish ⟩I ∘ p ]T} {B [ (⟨ finish ⟩I ∘ p) ↑ ]T} {s} (transp (Π A B s) m c t refl [ p ] refl) refl (q refl) refl) refl)
carried-function A B s m c t = cong (element (Π A B s [ ⟨ finish ⟩I ]T)) (sym (Πη {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ↑ ]T} {s}))

opaque
  unfolding back-to forth-to

  -- The kernel carries the argument back, and the first part of a pair along, by carrying them along lines of their own.
  back-as-carried : (A : Ty (Γ ▷I) i) (m : Int Γ) (c : Unchanging A m) (a : Tm Γ (A [ ⟨ finish ⟩I ]T)) →
    carried-to (A [ (pI ∘ pI) ,I (qI [ pI ]I ∪ opposite qI) ]T) (m [ pI ]I ∪ qI) (back-unchanging (A [ pI ↑I ]T) (m [ pI ]I) qI (unchanging-at {A = A} {m} c pI)) (a [ pI ] refl) ≡
      element A (carried-back A m c a)
  back-as-carried A m c a = refl

  forth-as-carried : (A : Ty (Γ ▷I) i) (m : Int Γ) (c : Unchanging A m) (a : Tm Γ (A [ ⟨ start ⟩I ]T)) →
    carried-to (A [ (pI ∘ pI) ,I (qI [ pI ]I ∩ qI) ]T) (m [ pI ]I ∪ opposite qI) (forth-unchanging (A [ pI ↑I ]T) (m [ pI ]I) qI (unchanging-at {A = A} {m} c pI)) (a [ pI ] refl) ≡
      element A (carried-forth A m c a)
  forth-as-carried A m c a = refl

-- A carried pair is the first part at the end of its line, and the second part carried along this line.
carried-pair : (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : k ≡ larger i j) (m : Int Γ) (c : Unchanging (Σ A B s) m) (d : Unchanging-parts (parts A B) m) (t : Tm Γ (Σ A B s [ ⟨ start ⟩I ]T)) →
  carried-to (Σ A B s) m c t ≡ element (Σ A B s [ ⟨ finish ⟩I ]T) (Pairs.Carry.joined A B s m t (carried-forth A m (first-unchanging A B m d) (Pairs.Carry.front A B s m t)) (Pairs.second-unchanging A B m d (Pairs.Carry.front A B s m t)) refl)
carried-pair A B s m c d t = cong (element (Σ A B s [ ⟨ finish ⟩I ]T)) (Pairs.Carry.Carried-to.result (Pairs.Carry.pair-carried A B s m t c d) (Pairs.second-unchanging A B m d (Pairs.Carry.front A B s m t)) refl)
