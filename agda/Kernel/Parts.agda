module Kernel.Parts where

open import Equality
open import Syntax.Contexts
open import Terms.TwoUniverses using (Π; lam; app; Πη; Σ; pair; part₁; part₂; pair-parts)
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Universes
open import Terms.EqualParts public
open import Terms.Larger using (larger)
open import Kernel.Worlds
open import Kernel.Meanings

-- The kernel relies on equal parts: when it applies a function, it takes the parts of the type that it computed for the function, and not those
-- that the function was defined with. Terms/EqualParts.agda proves that they are the same.

private variable
  k i' j' k' : Nat

-- Functions, or pairs, that are the same entry have the same parts, and are the same function or pair.
data Function (Γ : Con) : Set where
  function : (A : Ty Γ i) (B : Ty (Γ ▷ A) j) (s : k ≡ larger i j) → Tm Γ (Π A B s) → Function Γ

functions-same : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Π A' B' s')} →
  element (Π A B s) t ≡ element (Π A' B' s') t' → function A B s t ≡ function A' B' s' t'
functions-same f e = sized f (same-size e) e
  where
  typed : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k ≡ larger i' j'} {t' : Tm Γ (Π A' B' s')} →
    dependent A B ≡ dependent A' B' → element (Π A B s) t ≡ element (Π A' B' s') t' → function A B s t ≡ function A' B' s' t'
  typed {A = A} {B} {s} refl e = cong (function A B s) (same-term e)
  sized : Faceless Γ → k ≡ k' → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Π A' B' s')} →
    element (Π A B s) t ≡ element (Π A' B' s') t' → function A B s t ≡ function A' B' s' t'
  sized f refl {s = s} {s' = s'} e = typed (of-functions f {s = s} {s' = s'} (same-type e)) e

data Dependent-pair (Γ : Con) : Set where
  pair-of : (A : Ty Γ i) (B : Ty (Γ ▷ A) j) (s : k ≡ larger i j) → Tm Γ (Σ A B s) → Dependent-pair Γ

pairs-same : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Σ A' B' s')} →
  element (Σ A B s) t ≡ element (Σ A' B' s') t' → pair-of A B s t ≡ pair-of A' B' s' t'
pairs-same f e = sized f (same-size e) e
  where
  typed : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k ≡ larger i' j'} {t' : Tm Γ (Σ A' B' s')} →
    dependent A B ≡ dependent A' B' → element (Σ A B s) t ≡ element (Σ A' B' s') t' → pair-of A B s t ≡ pair-of A' B' s' t'
  typed {A = A} {B} {s} refl e = cong (pair-of A B s) (same-term e)
  sized : Faceless Γ → k ≡ k' → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Σ A' B' s')} →
    element (Σ A B s) t ≡ element (Σ A' B' s') t' → pair-of A B s t ≡ pair-of A' B' s' t'
  sized f refl {s = s} {s' = s'} e = typed (of-pairs f {s = s} {s' = s'} (same-type e)) e

-- A function as what is under its binder, and a path as what is at a point of its line
opened : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm Γ (Π A B s) → Body Γ
opened {A = A} {B} {s} t = body A (element B (app {B = B [ p ↑ ]T} {s} (t [ p ] refl) refl (q refl) refl))

as-body : Function Γ → Body Γ
as-body (function A B s t) = opened {B = B} {s} t

function-parts : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm (Γ ▷ A') B'} →
  element (Π A B s) t ≡ element (Π A' B' s') (lam {B = B'} {s'} t' refl) → body A' (element B' t') ≡ opened {B = B} {s} t
function-parts f e = sym (cong as-body (functions-same f e))

Path-at : {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → Tm Γ (Path A s e) → Entry (Γ ▷I)
Path-at {A = A} w = element A (point (w [ pI ] refl) refl qI refl)

first-entry second-entry : Dependent-pair Γ → Entry Γ
first-entry (pair-of A B s t) = element A (part₁ {B = B} {s} t refl refl)
second-entry (pair-of A B s t) = element (B [ ⟨ part₁ {B = B} {s} t refl refl ⟩ ]T) (part₂ {B = B} {s} t refl refl)

first-part : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {a : Tm Γ A'} {b : Tm Γ (B' [ ⟨ a ⟩ ]T)} →
  element (Σ A B s) t ≡ element (Σ A' B' s') (pair {B = B'} {s'} a b refl) → element A' a ≡ element A (part₁ {B = B} {s} t refl refl)
first-part f e = sym (cong first-entry (pairs-same f e))

second-part : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {a : Tm Γ A'} {b : Tm Γ (B' [ ⟨ a ⟩ ]T)} →
  element (Σ A B s) t ≡ element (Σ A' B' s') (pair {B = B'} {s'} a b refl) →
  element (B' [ ⟨ a ⟩ ]T) b ≡ element (B [ ⟨ part₁ {B = B} {s} t refl refl ⟩ ]T) (part₂ {B = B} {s} t refl refl)
second-part f e = sym (cong second-entry (pairs-same f e))

path-parts : Faceless Γ → {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
  {A' : Ty (Γ ▷I) j} {t : Tm (Γ ▷I) A'} →
  element (Path A s e) w ≡ element (Path A' (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) →
  element A' t ≡ element A (point (w [ pI ] refl) refl qI refl)
path-parts f h = sized f (same-size h) h
  where
  typed : {i : Nat} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
    {A' : Ty (Γ ▷I) i} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} {t : Tm (Γ ▷I) A'} {a : t [ ⟨ start ⟩I ] refl ≡ s'}
    {b : t [ ⟨ finish ⟩I ] refl ≡ e'} → between-ends A s e ≡ between-ends A' s' e' →
    element (Path A s e) w ≡ element (Path A' s' e') (along t a b refl) → element A' t ≡ element A (point (w [ pI ] refl) refl qI refl)
  typed refl h with same-term h
  ... | refl = refl
  sized : Faceless Γ → {i j : Nat} → i ≡ j → {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
    {A' : Ty (Γ ▷I) j} {t : Tm (Γ ▷I) A'} →
    element (Path A s e) w ≡ element (Path A' (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) →
    element A' t ≡ element A (point (w [ pI ] refl) refl qI refl)
  sized f refl h = typed (of-paths f (same-type h)) h
