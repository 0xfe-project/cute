module Kernel.PartsThere where

open import Equality
open import Syntax.Contexts
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Universes
open import Built
open import Cubes.Cube
open import Cubes.Decisions using (Decisions; ⊥ᵖ)
open import Cubes.Forms
open import Decided using (decisions)
open import Kernel.Contradiction using (all-same)
open import Kernel.Parts
open Decisions decisions using (same-on-face)

-- What is needed about equal parts, in one context. A universe can be a type of functions, pairs or paths only where the start is the finish.
record Equal-parts-in (Γ : Con) : Prop where
  field
    of-functions : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → Π A B ≡ Π A' B' → dependent A B ≡ dependent A' B'
    of-pairs : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → Σ A B ≡ Σ A' B' → dependent A B ≡ dependent A' B'
    of-paths : {A A' : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)}
      {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} → Path A s e ≡ Path A' s' e' → between A s e ≡ between A' s' e'
    functions-apart : {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → U i ≡ Π A B → start {Γ} ≡ finish
    pairs-apart : {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → U i ≡ Σ A B → start {Γ} ≡ finish
    paths-apart : {A : Ty (Γ ▷I) (suc i)} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → U i ≡ Path A s e → start {Γ} ≡ finish

private variable
  Ψ : Cube

nothing-follows : {P : Prop} → ⊥ᵖ → P
nothing-follows ()

-- The parts of a type, read from how it is built
parts-from : Dependent Γ i → Form Γ i → Dependent Γ i
parts-from d (functions A B) = dependent A B
parts-from d (pairs A B) = dependent A B
parts-from d f = d

line-from : Between Γ i → Form Γ i → Between Γ i
line-from b (paths A s e) = between A s e
line-from b f = b

functions-over : {A A' : Ty (cube Ψ) i} {B : Ty (cube Ψ ▷ A) i} {B' : Ty (cube Ψ ▷ A') i} → Π A B ≡ Π A' B' → dependent A B ≡ dependent A' B'
functions-over {A = A} {B = B} e = cong (parts-from (dependent A B)) (same-functions e)

pairs-over : {A A' : Ty (cube Ψ) i} {B : Ty (cube Ψ ▷ A) i} {B' : Ty (cube Ψ ▷ A') i} → Σ A B ≡ Σ A' B' → dependent A B ≡ dependent A' B'
pairs-over {A = A} {B = B} e = cong (parts-from (dependent A B)) (same-pairs e)

paths-over : {A A' : Ty (cube Ψ ▷I) i} {s : Tm (cube Ψ) (A [ ⟨ start ⟩I ]T)} {e : Tm (cube Ψ) (A [ ⟨ finish ⟩I ]T)} {s' : Tm (cube Ψ) (A' [ ⟨ start ⟩I ]T)}
  {e' : Tm (cube Ψ) (A' [ ⟨ finish ⟩I ]T)} → Path A s e ≡ Path A' s' e' → between A s e ≡ between A' s' e'
paths-over {A = A} {s = s} {e} h = cong (line-from (between A s e)) (same-paths h)

-- All of it holds where there is nothing but places.
over-places : ∀ Ψ → Equal-parts-in (cube Ψ)
over-places Ψ = record
  { of-functions = functions-over ; of-pairs = pairs-over ; of-paths = paths-over
  ; functions-apart = λ e → nothing-follows (universe-no-functions e)
  ; pairs-apart = λ e → nothing-follows (universe-no-pairs e)
  ; paths-apart = λ e → nothing-follows (universe-no-paths e) }

-- All of it holds where the start is the finish.
where-ends-meet : start {Γ} ≡ finish → Equal-parts-in Γ
where-ends-meet {Γ = Γ} m = record
  { of-functions = λ _ → same-dependent (all-same m _ _) _ _ ; of-pairs = λ _ → same-dependent (all-same m _ _) _ _ ; of-paths = λ _ → same-between (all-same (cong (_[ pI ]I) m) _ _) _ _ _ _
  ; functions-apart = λ _ → m ; pairs-apart = λ _ → m ; paths-apart = λ _ → m }
  where
  same-dependent : ∀ {i} {A A' : Ty Γ i} → A ≡ A' → (B : Ty (Γ ▷ A) i) (B' : Ty (Γ ▷ A') i) → dependent A B ≡ dependent A' B'
  same-dependent refl B B' = cong (dependent _) (all-same (cong (_[ p ]I) m) B B')
  same-between : ∀ {i} {A A' : Ty (Γ ▷I) i} → A ≡ A' → (s : Tm Γ (A [ ⟨ start ⟩I ]T)) (e : Tm Γ (A [ ⟨ finish ⟩I ]T)) (s' : Tm Γ (A' [ ⟨ start ⟩I ]T)) (e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)) →
    between A s e ≡ between A' s' e'
  same-between {A = A} refl s e s' e' = both (trans (sym (absurd-any m s)) (absurd-any m s')) (trans (sym (absurd-any m e)) (absurd-any m e'))
    where
    both : ∀ {s s' e e'} → s ≡ s' → e ≡ e' → between A s e ≡ between A s' e'
    both refl refl = refl

-- On a face of a cube, types are equal if they are equal over every cube that reaches the face, also when they depend on one more element or place.
module _ {Ψ : Cube} {r : Int (cube Ψ)} where
  private
    Face : Con
    Face = cube Ψ ▷F r

    reach : ∀ {Φ} (γ : Φ ⇒ Ψ) → r [ γ ]I ≡ finish → Sub (cube Φ) Face
    reach γ f = γ ,F f

  types-on-face : {A B : Ty Face i} → (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → A [ reach γ f ]T ≡ B [ reach γ f ]T) → A ≡ B
  types-on-face {A = A} {B} h = cong El (same-on-face Ψ r (code A refl) (code B refl) λ Φ γ f → cong (λ X → code X refl) (h Φ γ f))

  families-on-face : {A : Ty Face i} {B C : Ty (Face ▷ A) i} → (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → B [ reach γ f ↑ ]T ≡ C [ reach γ f ↑ ]T) → B ≡ C
  families-on-face {i = i} {A} {B} {C} h = cong back (same-on-face Ψ r (over B) (over C) λ Φ γ f → cong (over-cube (reach γ f)) (h Φ γ f))
    where
    at-raised : ∀ {Γ} {A : Ty Γ i} → Ty (Γ ▷ A) i → Tm Γ (Π (Up A) (U i))
    at-raised {A = A} B = lam (code (B [ p , lower {A = A [ p ]T} (q refl) refl refl [ refl ] ]T) refl) refl
    over : Ty (Face ▷ A) i → Tm Face (Π (Up A) (U i))
    over = at-raised
    over-cube : ∀ {Φ} (σ : Sub (cube Φ) Face) → Ty (cube Φ ▷ A [ σ ]T) i → Tm (cube Φ) (Π (Up (A [ σ ]T)) (U i))
    over-cube σ = at-raised
    back : Tm Face (Π (Up A) (U i)) → Ty (Face ▷ A) i
    back t = El (app {A = Up (A [ p ]T)} {U i} (t [ p ] refl) refl (raise (q refl) refl) refl)

  lines-on-face : {A B : Ty (Face ▷I) i} → (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → A [ reach γ f ↑I ]T ≡ B [ reach γ f ↑I ]T) → A ≡ B
  lines-on-face {A = A} {B} h = cong (_[ there ]T) (other {A [ back ]T} {B [ back ]T} λ Φ γ f → cong (_[ id ,I (qI [ γ ]I) ]T) (h Φ (pI ∘ γ) f))
    where
    there : Sub (Face ▷I) (cube (Ψ +) ▷F r [ pI ]I)
    there = (pF ↑I) ,F cong (_[ pI ]I) (on-face {r = r})
    back : Sub (cube (Ψ +) ▷F r [ pI ]I) (Face ▷I)
    back = ((pI ∘ pF) ,F on-face) ,I (qI [ pF ]I)
    other : {A B : Ty (cube (Ψ +) ▷F r [ pI ]I) _} → (∀ Φ (γ : Φ ⇒ Ψ +) (f : r [ pI ∘ γ ]I ≡ finish) → A [ γ ,F f ]T ≡ B [ γ ,F f ]T) → A ≡ B
    other {A} {B} h = cong El (same-on-face (Ψ +) (r [ pI ]I) (code A refl) (code B refl) λ Φ γ f → cong (λ X → code X refl) (h Φ γ f))

  -- So equal types on a face have equal parts, whether the face is reached or not.
  dependents-on-face : {A A' : Ty Face i} {B : Ty (Face ▷ A) i} {B' : Ty (Face ▷ A') i} →
    (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → dependent (A [ reach γ f ]T) (B [ reach γ f ↑ ]T) ≡ dependent (A' [ reach γ f ]T) (B' [ reach γ f ↑ ]T)) →
    dependent A B ≡ dependent A' B'
  dependents-on-face {i = i} {A} {A'} h = by (types-on-face λ Φ γ f → cong domain (h Φ γ f)) h
    where
    domain : ∀ {Γ} → Dependent Γ i → Ty Γ i
    domain (dependent A B) = A
    result : ∀ {Γ} {A : Ty Γ i} {B B' : Ty (Γ ▷ A) i} → dependent A B ≡ dependent A B' → B ≡ B'
    result refl = refl
    by : ∀ {A'} → A ≡ A' → {B : Ty (Face ▷ A) i} {B' : Ty (Face ▷ A') i} →
      (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → dependent (A [ reach γ f ]T) (B [ reach γ f ↑ ]T) ≡ dependent (A' [ reach γ f ]T) (B' [ reach γ f ↑ ]T)) → dependent A B ≡ dependent A' B'
    by refl h = cong (dependent A) (families-on-face λ Φ γ f → result (h Φ γ f))

  functions-on-face : {A A' : Ty Face i} {B : Ty (Face ▷ A) i} {B' : Ty (Face ▷ A') i} → Π A B ≡ Π A' B' → dependent A B ≡ dependent A' B'
  functions-on-face e = dependents-on-face λ Φ γ f → functions-over (cong (_[ reach γ f ]T) e)

  pairs-on-face : {A A' : Ty Face i} {B : Ty (Face ▷ A) i} {B' : Ty (Face ▷ A') i} → Σ A B ≡ Σ A' B' → dependent A B ≡ dependent A' B'
  pairs-on-face e = dependents-on-face λ Φ γ f → pairs-over (cong (_[ reach γ f ]T) e)

  paths-on-face : {A A' : Ty (Face ▷I) i} {s : Tm Face (A [ ⟨ start ⟩I ]T)} {e : Tm Face (A [ ⟨ finish ⟩I ]T)} {s' : Tm Face (A' [ ⟨ start ⟩I ]T)}
    {e' : Tm Face (A' [ ⟨ finish ⟩I ]T)} → Path A s e ≡ Path A' s' e' → between A s e ≡ between A' s' e'
  paths-on-face {i = i} {A} {A'} {s} {e} {s'} {e'} h = by (lines-on-face λ Φ γ f → cong line (there Φ γ f)) s' e' there
    where
    Over-cubes : (A' : Ty (Face ▷I) i) → Tm Face (A' [ ⟨ start ⟩I ]T) → Tm Face (A' [ ⟨ finish ⟩I ]T) → Prop
    Over-cubes A' s' e' = ∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → between (A [ reach γ f ↑I ]T) (s [ reach γ f ] refl) (e [ reach γ f ] refl) ≡
      between (A' [ reach γ f ↑I ]T) (s' [ reach γ f ] refl) (e' [ reach γ f ] refl)
    there : Over-cubes A' s' e'
    there Φ γ f = paths-over (cong (_[ reach γ f ]T) h)
    line : ∀ {Γ} → Between Γ i → Ty (Γ ▷I) i
    line (between A s e) = A
    left : ∀ {Γ} {A : Ty (Γ ▷I) i} {s s' e e'} → between A s e ≡ between A s' e' → s ≡ s'
    left refl = refl
    right : ∀ {Γ} {A : Ty (Γ ▷I) i} {s s' e e'} → between A s e ≡ between A s' e' → e ≡ e'
    right refl = refl
    both : ∀ {s s' e e'} → s ≡ s' → e ≡ e' → between A s e ≡ between A s' e'
    both refl refl = refl
    by : ∀ {A'} → A ≡ A' → (s' : Tm Face (A' [ ⟨ start ⟩I ]T)) (e' : Tm Face (A' [ ⟨ finish ⟩I ]T)) → Over-cubes A' s' e' → between A s e ≡ between A' s' e'
    by refl s' e' h = both (same-on-face Ψ r s s' λ Φ γ f → left (h Φ γ f)) (same-on-face Ψ r e e' λ Φ γ f → right (h Φ γ f))

  -- If a universe is a type of functions on a face, no cube reaches the face, and all elements of a type are equal there.
  functions-nowhere : {A : Ty Face (suc i)} {B : Ty (Face ▷ A) (suc i)} → U i ≡ Π A B → {C : Ty Face j} (t u : Tm Face C) → t ≡ u
  functions-nowhere e t u = same-on-face Ψ r t u λ Φ γ f → nothing-follows (universe-no-functions (cong (_[ reach γ f ]T) e))

  pairs-nowhere : {A : Ty Face (suc i)} {B : Ty (Face ▷ A) (suc i)} → U i ≡ Σ A B → {C : Ty Face j} (t u : Tm Face C) → t ≡ u
  pairs-nowhere e t u = same-on-face Ψ r t u λ Φ γ f → nothing-follows (universe-no-pairs (cong (_[ reach γ f ]T) e))

  paths-nowhere : {A : Ty (Face ▷I) (suc i)} {a : Tm Face (A [ ⟨ start ⟩I ]T)} {b : Tm Face (A [ ⟨ finish ⟩I ]T)} → U i ≡ Path A a b → {C : Ty Face j} (t u : Tm Face C) → t ≡ u
  paths-nowhere e t u = same-on-face Ψ r t u λ Φ γ f → nothing-follows (universe-no-paths (cong (_[ reach γ f ]T) e))
