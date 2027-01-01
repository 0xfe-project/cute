module Kernel.Parts where

open import Equality
open import Syntax.Contexts
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Universes
open import WithoutTypes using (No-face; nothing; _and-variable; _and-place)
open import Kernel.Heff using (Bool; True)
open import Kernel.Worlds
open import Kernel.Meanings

-- A type with another one that depends on it, and a line of types with an element at each end
data Dependent (Γ : Con) (i : Nat) : Set where
  dependent : (A : Ty Γ i) → Ty (Γ ▷ A) i → Dependent Γ i

data Between (Γ : Con) (i : Nat) : Set where
  between : (A : Ty (Γ ▷I) i) → Tm Γ (A [ ⟨ start ⟩I ]T) → Tm Γ (A [ ⟨ finish ⟩I ]T) → Between Γ i

data Never : Prop where

-- What is needed about equal parts, in one context. Equal types of functions, pairs and paths have equal parts, and a universe can be such a
-- type only where the start is the finish. The kernel relies on this: when it applies a function, it takes the parts of the type that it
-- computed for the function, and not those that the function was defined with. When it compares two types, it does not look first whether
-- they are in the same universe. Kernel/PartsThere.agda proves it for contexts that have nothing but places in them. For contexts with
-- variables it is not proved.
record Equal-parts-in (Γ : Con) : Prop where
  field
    of-functions : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → Π A B ≡ Π A' B' → dependent A B ≡ dependent A' B'
    of-pairs : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → Σ A B ≡ Σ A' B' → dependent A B ≡ dependent A' B'
    of-paths : {A A' : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)}
      {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} → Path A s e ≡ Path A' s' e' → between A s e ≡ between A' s' e'
    functions-apart : {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → U i ≡ Π A B → start {Γ} ≡ finish
    pairs-apart : {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → U i ≡ Σ A B → start {Γ} ≡ finish
    paths-apart : {A : Ty (Γ ▷I) (suc i)} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → U i ≡ Path A s e → start {Γ} ≡ finish

-- The contexts that the kernel reaches when it checks a definition. They have no faces, and they have variables only where these are allowed.
data Reached (variables : Bool) : Con → Set where
  nothing : Reached variables ◇
  _and-variable[_] : {A : Ty Γ i} → Reached variables Γ → variables ≡ True → Reached variables (Γ ▷ A)
  _and-place : Reached variables Γ → Reached variables (Γ ▷I)

no-face : ∀ {variables} → Reached variables Γ → No-face Γ
no-face nothing = nothing
no-face (n and-variable[ _ ]) = no-face n and-variable
no-face (n and-place) = no-face n and-place

-- A function as what is under its binder, and a path as what is at a point of its line
opened : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → Tm Γ (Π A B) → Body Γ
opened {A = A} {B} t = body A (element B (app (t [ p ] refl) refl (q refl) refl))

module _ (parts : Equal-parts-in Γ) where
  open Equal-parts-in parts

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

module _ (parts : Equal-parts-in Γ) where
  open Equal-parts-in parts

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
      {b : t [ ⟨ finish ⟩I ] refl ≡ e'} → between A s e ≡ between A' s' e' →
      element (Path A s e) w ≡ element (Path A' s' e') (along t a b refl) → element A' t ≡ element A (point (w [ pI ] refl) refl qI refl)
    typed refl h with same-term h
    ... | refl = refl
    sized : {i j : Nat} → i ≡ j → {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
      {A' : Ty (Γ ▷I) j} {t : Tm (Γ ▷I) A'} →
      element (Path A s e) w ≡ element (Path A' (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) →
      element A' t ≡ element A (point (w [ pI ] refl) refl qI refl)
    sized refl h = typed (of-paths (same-type h)) h
