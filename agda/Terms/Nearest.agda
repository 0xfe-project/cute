module Terms.Nearest where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Terms.Equivalences
open import Terms.Between
open import Syntax.Kan
open import Terms.Ways

-- The one element of a type, and the path from it to any other
contraction : (F : Ty Γ i) → Ty (Γ ▷ F) i
contraction F = Contracts (F [ p ]T) (q refl)

opaque
  center : {F : Ty Γ i} → Tm Γ C → C ≡ Single F → D ≡ F → Tm Γ D
  center {F = F} s e d = part₁ {A = F} {contraction F} s (trans e (Single-by F)) d

  center[] : {F C D : Ty Γ i} {s : Tm Γ C} {e : C ≡ Single F} {d : D ≡ F} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    center {F = F} s e d [ σ ] e' ≡ center {F = F [ σ ]T} (s [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  center[] = refl
{-# REWRITE center[] #-}

opaque
  unfolding center

  toward : {F : Ty Γ i} (s : Tm Γ C) (e : C ≡ Single F) (z : Tm Γ F) → D ≡ Between F (center {F = F} s e refl) z → Tm Γ D
  toward {F = F} s e z d = path-to {F = F} {center {F = F} s e refl} (part₂ {A = F} {contraction F} s (trans e (Single-by F)) refl) refl z d

  toward[] : {F C D : Ty Γ i} {s : Tm Γ C} {e : C ≡ Single F} {z : Tm Γ F} {d : D ≡ Between F (center {F = F} s e refl) z} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    toward {F = F} s e z d [ σ ] e' ≡ toward {F = F [ σ ]T} (s [ σ ] refl) (cong (_[ σ ]T) e) (z [ σ ] refl) (trans e' (cong (_[ σ ]T) d))
  toward[] = refl
{-# REWRITE toward[] #-}

opaque
  -- The place k on the way from the one element to z
  approach-at : {F : Ty Γ i} → Tm Γ C → C ≡ Single F → Tm Γ F → Int Γ → D ≡ F → Tm Γ D
  approach-at {F = F} s e z k d = at {A = F} {center {F = F} s e refl} {z} (toward {F = F} s e z refl) refl k d

  approach-start : {F C D : Ty Γ i} {s : Tm Γ C} {e : C ≡ Single F} {z : Tm Γ F} {d : D ≡ F} → approach-at {F = F} s e z start d ≡ center {F = F} s e d
  approach-start = refl

  approach-finish : {F C D : Ty Γ i} {s : Tm Γ C} {e : C ≡ Single F} {z : Tm Γ F} {d : D ≡ F} → approach-at {F = F} s e z finish d ≡ z [ id ] d
  approach-finish = refl

  approach-at[] : {F C D : Ty Γ i} {s : Tm Γ C} {e : C ≡ Single F} {z : Tm Γ F} {k : Int Γ} {d : D ≡ F} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    approach-at {F = F} s e z k d [ σ ] e' ≡ approach-at {F = F [ σ ]T} (s [ σ ] refl) (cong (_[ σ ]T) e) (z [ σ ] refl) (k [ σ ]I) (trans e' (cong (_[ σ ]T) d))
  approach-at[] = refl
{-# REWRITE approach-start approach-finish approach-at[] #-}

opaque
  approach : {F : Ty Γ i} → Tm Γ (Single F) → Tm Γ F → Tm (Γ ▷I) (F [ pI ]T)
  approach {F = F} s z = approach-at {F = F [ pI ]T} (s [ pI ] refl) refl (z [ pI ] refl) qI refl

  approach-place : {F : Ty Γ i} (s : Tm Γ (Single F)) (z : Tm Γ F) (σ : Sub Δ Γ) (k : Int Δ) → approach {F = F} s z [ σ ,I k ] refl ≡ approach-at {F = F [ σ ]T} (s [ σ ] refl) refl (z [ σ ] refl) k refl
  approach-place s z σ k = refl

-- An element that a function takes to y, up to a path from its image to y
module _ {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} where
  images : Ty (Γ ▷ T) i
  images = Between (B [ p ]T) (call {T = T [ p ]T} {B [ p ]T} (f [ p ] refl) (q refl)) (y [ p ] refl)

  opaque
    near : (x : Tm Γ T) → Tm Γ (Between B (call {T = T} {B} f x) y) → C ≡ Fibre T B f y → Tm Γ C
    near x w e = pair {A = T} {images} x w (trans e (Fibre-by T B f y))

    element : Tm Γ C → C ≡ Fibre T B f y → D ≡ T → Tm Γ D
    element z e d = part₁ {A = T} {images} z (trans e (Fibre-by T B f y)) d

opaque
  unfolding near

  element-near : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {x : Tm Γ T} {w : Tm Γ (Between B (call {T = T} {B} f x) y)} {e e' : C ≡ Fibre T B f y} {d : D ≡ T} →
    element {T = T} {B} {f} {y} (near {T = T} {B} {f} {y} x w e) e' d ≡ x [ id ] d
  element-near = refl

  near[] : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C : Ty Γ i} {x : Tm Γ T} {w : Tm Γ (Between B (call {T = T} {B} f x) y)} {e : C ≡ Fibre T B f y} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ C [ σ ]T} →
    near {T = T} {B} {f} {y} x w e [ σ ] e' ≡ near {T = T [ σ ]T} {B [ σ ]T} {f [ σ ] refl} {y [ σ ] refl} (x [ σ ] refl) (w [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
  near[] = refl

  element[] : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {z : Tm Γ C} {e : C ≡ Fibre T B f y} {d : D ≡ T} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    element {T = T} {B} {f} {y} z e d [ σ ] e' ≡ element {T = T [ σ ]T} {B [ σ ]T} {f [ σ ] refl} {y [ σ ] refl} (z [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  element[] = refl
{-# REWRITE element-near near[] element[] #-}

opaque
  unfolding near element-near element[]

  path-of : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} (z : Tm Γ C) (e : C ≡ Fibre T B f y) → D ≡ Between B (call {T = T} {B} f (element {T = T} {B} {f} {y} z e refl)) y → Tm Γ D
  path-of {T = T} {B} {f} {y} z e d = part₂ {A = T} {images {T = T} {B} {f} {y}} z (trans e (Fibre-by T B f y)) d

  path-near : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {x : Tm Γ T} {w : Tm Γ (Between B (call {T = T} {B} f x) y)} {e e' : C ≡ Fibre T B f y} {d : D ≡ Between B (call {T = T} {B} f x) y} →
    path-of {T = T} {B} {f} {y} (near {T = T} {B} {f} {y} x w e) e' d ≡ w [ id ] d
  path-near = refl

  path-of[] : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {z : Tm Γ C} {e : C ≡ Fibre T B f y} {d : D ≡ Between B (call {T = T} {B} f (element {T = T} {B} {f} {y} z e refl)) y} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    path-of {T = T} {B} {f} {y} z e d [ σ ] e' ≡ path-of {T = T [ σ ]T} {B [ σ ]T} {f [ σ ] refl} {y [ σ ] refl} (z [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  path-of[] = refl
{-# REWRITE path-near path-of[] #-}

opaque
  -- The place k on the way from y to the image of the element
  way-back-at : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} → Tm Γ C → C ≡ Fibre T B f y → Int Γ → D ≡ B → Tm Γ D
  way-back-at {T = T} {B} {f} {y} z e k d = at {A = B} {call {T = T} {B} f (element {T = T} {B} {f} {y} z e refl)} {y} (path-of {T = T} {B} {f} {y} z e refl) refl (opposite k) d

  way-back-start : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {z : Tm Γ C} {e : C ≡ Fibre T B f y} {d : D ≡ B} → way-back-at {T = T} {B} {f} {y} z e start d ≡ y [ id ] d
  way-back-start = refl

  way-back-finish : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {z : Tm Γ C} {e : C ≡ Fibre T B f y} {d : D ≡ B} →
    way-back-at {T = T} {B} {f} {y} z e finish d ≡ call {T = T} {B} f (element {T = T} {B} {f} {y} z e refl) [ id ] d
  way-back-finish = refl

  way-back-at[] : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {z : Tm Γ C} {e : C ≡ Fibre T B f y} {k : Int Γ} {d : D ≡ B} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    way-back-at {T = T} {B} {f} {y} z e k d [ σ ] e' ≡ way-back-at {T = T [ σ ]T} {B [ σ ]T} {f [ σ ] refl} {y [ σ ] refl} (z [ σ ] refl) (cong (_[ σ ]T) e) (k [ σ ]I) (trans e' (cong (_[ σ ]T) d))
  way-back-at[] = refl

  -- An element that is taken to y itself
  exactly : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} (x : Tm Γ T) → call {T = T} {B} f x ≡ y → C ≡ Fibre T B f y → Tm Γ C
  exactly {T = T} {B} {f} {y} x h e = near {T = T} {B} {f} {y} x (line-to-path {A = B} {call {T = T} {B} f x} {y} (y [ pI ] refl) (sym h) refl refl) e

  exactly[] : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C : Ty Γ i} {x : Tm Γ T} {h : call {T = T} {B} f x ≡ y} {e : C ≡ Fibre T B f y} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ C [ σ ]T} →
    exactly {T = T} {B} {f} {y} x h e [ σ ] e' ≡ exactly {T = T [ σ ]T} {B [ σ ]T} {f [ σ ] refl} {y [ σ ] refl} (x [ σ ] refl) (cong (λ v → v [ σ ] refl) h) (trans e' (cong (_[ σ ]T) e))
  exactly[] = refl

  element-exactly : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {x : Tm Γ T} {h : call {T = T} {B} f x ≡ y} {e e' : C ≡ Fibre T B f y} {d : D ≡ T} →
    element {T = T} {B} {f} {y} (exactly {T = T} {B} {f} {y} x h e) e' d ≡ x [ id ] d
  element-exactly = refl

  way-exactly : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {C D : Ty Γ i} {x : Tm Γ T} {h : call {T = T} {B} f x ≡ y} {e e' : C ≡ Fibre T B f y} {k : Int Γ} {d : D ≡ B} →
    way-back-at {T = T} {B} {f} {y} (exactly {T = T} {B} {f} {y} x h e) e' k d ≡ y [ id ] d
  way-exactly = refl
{-# REWRITE way-back-start way-back-finish way-back-at[] exactly[] element-exactly way-exactly #-}

-- The way of an element that is taken to y itself stays at y.
way-of-exact : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {z : Tm Γ (Fibre T B f y)} {x : Tm Γ T} {h : call {T = T} {B} f x ≡ y} →
  z ≡ exactly {T = T} {B} {f} {y} x h refl → (k : Int Γ) → way-back-at {T = T} {B} {f} {y} z refl k refl ≡ y
way-of-exact refl k = refl

opaque
  way-back : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} → Tm Γ (Fibre T B f y) → Tm (Γ ▷I) (B [ pI ]T)
  way-back {T = T} {B} {f} {y} z = way-back-at {T = T [ pI ]T} {B [ pI ]T} {f [ pI ] refl} {y [ pI ] refl} (z [ pI ] refl) refl qI refl

  way-back-place : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} (z : Tm Γ (Fibre T B f y)) (σ : Sub Δ Γ) (k : Int Δ) → way-back {T = T} {B} {f} {y} z [ σ ,I k ] refl ≡
    way-back-at {T = T [ σ ]T} {B [ σ ]T} {f [ σ ] refl} {y [ σ ] refl} (z [ σ ] refl) refl k refl
  way-back-place z σ k = refl

  way-back-begins : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} (z : Tm Γ (Fibre T B f y)) → way-back {T = T} {B} {f} {y} z [ ⟨ start ⟩I ] refl ≡ y
  way-back-begins z = refl

  way-back-ends : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} (z : Tm Γ (Fibre T B f y)) → way-back {T = T} {B} {f} {y} z [ ⟨ finish ⟩I ] refl ≡ call {T = T} {B} f (element {T = T} {B} {f} {y} z refl refl)
  way-back-ends z = refl
