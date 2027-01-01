module Kernel.Parts where

open import Equality
open import Fragment.Contexts
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Places
open import Fragment.Universes
open import Fragment.Parts public
open import Fragment.EqualParts
open import Kernel.Worlds
open import Kernel.Meanings

-- The kernel relies on equal parts: when it applies a function, it takes the parts of the type that it computed for the function, and not those
-- that the function was defined with. Fragment/EqualParts.agda proves that they are the same.

-- A function as what is under its binder, and a path as what is at a point of its line
opened : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → Tm Γ (Π A B) → Body Γ
opened {A = A} {B} t = body A (element B (app (t [ p ] refl) refl (q refl) refl))

function-parts : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Π A B)} {A' : Ty Γ j} {B' : Ty (Γ ▷ A') j} {t' : Tm (Γ ▷ A') B'} →
  element (Π A B) t ≡ element (Π A' B') (lam t' refl) → body A' (element B' t') ≡ opened t
function-parts {i = i} {j = j} e = sized (same-size e) e
  where
  sized : {i j : Nat} → i ≡ j → {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Π A B)} {A' : Ty Γ j} {B' : Ty (Γ ▷ A') j} {t' : Tm (Γ ▷ A') B'} →
    element (Π A B) t ≡ element (Π A' B') (lam t' refl) → body A' (element B' t') ≡ opened t
  sized refl e = typed (of-functions (same-type e)) e
    where
    typed : {i : Nat} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Π A B)} {A' : Ty Γ i} {B' : Ty (Γ ▷ A') i} {t' : Tm (Γ ▷ A') B'} →
      dependent A B ≡ dependent A' B' → element (Π A B) t ≡ element (Π A' B') (lam t' refl) → body A' (element B' t') ≡ opened t
    typed refl e with same-term e
    ... | refl = refl

Path-at : {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → Tm Γ (Path A s e) → Entry (Γ ▷I)
Path-at {A = A} w = element A (point (w [ pI ] refl) refl qI refl)

first-part : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Σ A B)} {A' : Ty Γ j} {B' : Ty (Γ ▷ A') j} {a : Tm Γ A'} {b : Tm Γ (B' [ ⟨ a ⟩ ]T)} →
  element (Σ A B) t ≡ element (Σ A' B') (pair a b refl) → element A' a ≡ element A (part₁ t refl refl)
first-part e = sized (same-size e) e
  where
  typed : {i : Nat} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Σ A B)} {A' : Ty Γ i} {B' : Ty (Γ ▷ A') i} {a : Tm Γ A'} {b : Tm Γ (B' [ ⟨ a ⟩ ]T)} →
    dependent A B ≡ dependent A' B' → element (Σ A B) t ≡ element (Σ A' B') (pair a b refl) → element A' a ≡ element A (part₁ t refl refl)
  typed refl e with same-term e
  ... | refl = refl
  sized : {i j : Nat} → i ≡ j → {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Σ A B)} {A' : Ty Γ j} {B' : Ty (Γ ▷ A') j} {a : Tm Γ A'} {b : Tm Γ (B' [ ⟨ a ⟩ ]T)} →
    element (Σ A B) t ≡ element (Σ A' B') (pair a b refl) → element A' a ≡ element A (part₁ t refl refl)
  sized refl e = typed (of-pairs (same-type e)) e

second-part : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Σ A B)} {A' : Ty Γ j} {B' : Ty (Γ ▷ A') j} {a : Tm Γ A'} {b : Tm Γ (B' [ ⟨ a ⟩ ]T)} →
  element (Σ A B) t ≡ element (Σ A' B') (pair a b refl) → element (B' [ ⟨ a ⟩ ]T) b ≡ element (B [ ⟨ part₁ t refl refl ⟩ ]T) (part₂ t refl refl)
second-part e = sized (same-size e) e
  where
  typed : {i : Nat} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Σ A B)} {A' : Ty Γ i} {B' : Ty (Γ ▷ A') i} {a : Tm Γ A'} {b : Tm Γ (B' [ ⟨ a ⟩ ]T)} →
    dependent A B ≡ dependent A' B' → element (Σ A B) t ≡ element (Σ A' B') (pair a b refl) →
    element (B' [ ⟨ a ⟩ ]T) b ≡ element (B [ ⟨ part₁ t refl refl ⟩ ]T) (part₂ t refl refl)
  typed refl e with same-term e
  ... | refl = refl
  sized : {i j : Nat} → i ≡ j → {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Σ A B)} {A' : Ty Γ j} {B' : Ty (Γ ▷ A') j} {a : Tm Γ A'} {b : Tm Γ (B' [ ⟨ a ⟩ ]T)} →
    element (Σ A B) t ≡ element (Σ A' B') (pair a b refl) → element (B' [ ⟨ a ⟩ ]T) b ≡ element (B [ ⟨ part₁ t refl refl ⟩ ]T) (part₂ t refl refl)
  sized refl e = typed (of-pairs (same-type e)) e

path-parts : {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
  {A' : Ty (Γ ▷I) j} {t : Tm (Γ ▷I) A'} →
  element (Path A s e) w ≡ element (Path A' (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) →
  element A' t ≡ element A (point (w [ pI ] refl) refl qI refl)
path-parts h = sized (same-size h) h
  where
  typed : {i : Nat} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
    {A' : Ty (Γ ▷I) i} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} {t : Tm (Γ ▷I) A'} {a : t [ ⟨ start ⟩I ] refl ≡ s'}
    {b : t [ ⟨ finish ⟩I ] refl ≡ e'} → between-ends A s e ≡ between-ends A' s' e' →
    element (Path A s e) w ≡ element (Path A' s' e') (along t a b refl) → element A' t ≡ element A (point (w [ pI ] refl) refl qI refl)
  typed refl h with same-term h
  ... | refl = refl
  sized : {i j : Nat} → i ≡ j → {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
    {A' : Ty (Γ ▷I) j} {t : Tm (Γ ▷I) A'} →
    element (Path A s e) w ≡ element (Path A' (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) →
    element A' t ≡ element A (point (w [ pI ] refl) refl qI refl)
  sized refl h = typed (of-paths (same-type h)) h
