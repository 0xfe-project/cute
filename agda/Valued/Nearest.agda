import Cubes.Decisions

module Valued.Nearest (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Terms.Equivalences
open import Terms.Between
open import Terms.Nearest
open import Valued.Contexts Variables
open import Valued.Functions Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Between Variables decisions

-- The one element of a type and the way from it to any other, together with their values
opaque
  unfolding center

  centerᵛ : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω type-of (Singleᴷ F) → D ≡ω type-of F → Tmᵛ Γᵛ D
  centerᵛ {F = F} s e d = part₁ᵛ {A = type-of F} {contractionᵛ (type-of F)} s (transω e (Single-byᵛ F)) d

  syn-center : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Singleᴷ F)} {d : D ≡ω type-of F} → ⌊ centerᵛ {F = F} s e d ⌋ᵗ ≡ center {F = ⌊ type-of F ⌋ᵀ} ⌊ s ⌋ᵗ (same-types e) (same-types d)
  syn-center = refl

  centerᵛ[] : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Singleᴷ F)} {d : D ≡ω type-of F} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    centerᵛ {F = F} s e d [ σ ]ᵛ e' ≡ω centerᵛ {F = F [ σ ]ᴷᵛ} (s [ σ ]ᵛ refl) (type-at σ refl e) (type-at σ e' d)
  centerᵛ[] = refl
{-# REWRITE syn-center centerᵛ[] #-}

opaque
  unfolding toward centerᵛ

  towardᵛ : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} (s : Tmᵛ Γᵛ C) (e : C ≡ω type-of (Singleᴷ F)) (z : Tmᵛ Γᵛ (type-of F)) → D ≡ω Betweenᵛ (type-of F) (centerᵛ {F = F} s e refl) z → Tmᵛ Γᵛ D
  towardᵛ {F = F} s e z d = path-toᵛ {F = type-of F} {centerᵛ {F = F} s e refl} (part₂ᵛ {A = type-of F} {contractionᵛ (type-of F)} s (transω e (Single-byᵛ F)) refl) refl z d

  syn-toward : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Singleᴷ F)} {z : Tmᵛ Γᵛ (type-of F)} {d : D ≡ω Betweenᵛ (type-of F) (centerᵛ {F = F} s e refl) z} →
    ⌊ towardᵛ {F = F} s e z d ⌋ᵗ ≡ toward {F = ⌊ type-of F ⌋ᵀ} ⌊ s ⌋ᵗ (same-types e) ⌊ z ⌋ᵗ (same-types d)
  syn-toward = refl

  towardᵛ[] : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Singleᴷ F)} {z : Tmᵛ Γᵛ (type-of F)} {d : D ≡ω Betweenᵛ (type-of F) (centerᵛ {F = F} s e refl) z} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    towardᵛ {F = F} s e z d [ σ ]ᵛ e' ≡ω towardᵛ {F = F [ σ ]ᴷᵛ} (s [ σ ]ᵛ refl) (type-at σ refl e) (z [ σ ]ᵛ refl) (type-at σ e' d)
  towardᵛ[] = refl
{-# REWRITE syn-toward towardᵛ[] #-}

opaque
  unfolding approach-at

  approach-atᵛ : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω type-of (Singleᴷ F) → Tmᵛ Γᵛ (type-of F) → Int ⌊ Γᵛ ⌋ → D ≡ω type-of F → Tmᵛ Γᵛ D
  approach-atᵛ {F = F} s e z k d = atᵛ {A = type-of F} {centerᵛ {F = F} s e refl} {z} (towardᵛ {F = F} s e z refl) refl k d

  syn-approach-at : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Singleᴷ F)} {z : Tmᵛ Γᵛ (type-of F)} {k : Int ⌊ Γᵛ ⌋} {d : D ≡ω type-of F} →
    ⌊ approach-atᵛ {F = F} s e z k d ⌋ᵗ ≡ approach-at {F = ⌊ type-of F ⌋ᵀ} ⌊ s ⌋ᵗ (same-types e) ⌊ z ⌋ᵗ k (same-types d)
  syn-approach-at = refl

  approach-startᵛ : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Singleᴷ F)} {z : Tmᵛ Γᵛ (type-of F)} {d : D ≡ω type-of F} → approach-atᵛ {F = F} s e z start d ≡ω centerᵛ {F = F} s e d
  approach-startᵛ = refl

  approach-finishᵛ : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Singleᴷ F)} {z : Tmᵛ Γᵛ (type-of F)} {d : D ≡ω type-of F} → approach-atᵛ {F = F} s e z finish d ≡ω z [ idᵛ ]ᵛ d
  approach-finishᵛ = refl

  approach-atᵛ[] : {F : Kan Γᵛ i} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Singleᴷ F)} {z : Tmᵛ Γᵛ (type-of F)} {k : Int ⌊ Γᵛ ⌋} {d : D ≡ω type-of F} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    approach-atᵛ {F = F} s e z k d [ σ ]ᵛ e' ≡ω approach-atᵛ {F = F [ σ ]ᴷᵛ} (s [ σ ]ᵛ refl) (type-at σ refl e) (z [ σ ]ᵛ refl) (k [ ⌊ σ ⌋ˢ ]I) (type-at σ e' d)
  approach-atᵛ[] = refl
{-# REWRITE syn-approach-at approach-startᵛ approach-finishᵛ approach-atᵛ[] #-}

-- Elements of a fibre together with their values
opaque
  unfolding near element-near

  nearᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C : Tyᵛ Γᵛ i} (x : Tmᵛ Γᵛ (type-of T)) → Tmᵛ Γᵛ (Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f x) y) → C ≡ω type-of (Fibreᴷ T B f y) → Tmᵛ Γᵛ C
  nearᵛ {T = T} {B} {f} {y} x w e = pairᵛ {A = type-of T} {imagesᵛ (type-of T) (type-of B) f y} x w (transω e (Fibre-byᵛ T B f y))

  elementᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω type-of (Fibreᴷ T B f y) → D ≡ω type-of T → Tmᵛ Γᵛ D
  elementᵛ {T = T} {B} {f} {y} z e d = part₁ᵛ {A = type-of T} {imagesᵛ (type-of T) (type-of B) f y} z (transω e (Fibre-byᵛ T B f y)) d

  syn-near : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C : Tyᵛ Γᵛ i} {x : Tmᵛ Γᵛ (type-of T)} {w : Tmᵛ Γᵛ (Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f x) y)} {e : C ≡ω type-of (Fibreᴷ T B f y)} →
    ⌊ nearᵛ {T = T} {B} {f} {y} x w e ⌋ᵗ ≡ near {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B ⌋ᵀ} {⌊ f ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ x ⌋ᵗ ⌊ w ⌋ᵗ (same-types e)
  syn-near = refl

  syn-element : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {z : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω type-of T} → ⌊ elementᵛ {T = T} {B} {f} {y} z e d ⌋ᵗ ≡ element {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B ⌋ᵀ} {⌊ f ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ z ⌋ᵗ (same-types e) (same-types d)
  syn-element = refl

  element-nearᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {x : Tmᵛ Γᵛ (type-of T)} {w : Tmᵛ Γᵛ (Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f x) y)} {e e' : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω type-of T} →
    elementᵛ {T = T} {B} {f} {y} (nearᵛ {T = T} {B} {f} {y} x w e) e' d ≡ω x [ idᵛ ]ᵛ d
  element-nearᵛ = refl

  nearᵛ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C : Tyᵛ Γᵛ i} {x : Tmᵛ Γᵛ (type-of T)} {w : Tmᵛ Γᵛ (Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f x) y)} {e : C ≡ω type-of (Fibreᴷ T B f y)} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω C [ σ ]ᵛᵀ} →
    nearᵛ {T = T} {B} {f} {y} x w e [ σ ]ᵛ e' ≡ω nearᵛ {T = T [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (x [ σ ]ᵛ refl) (w [ σ ]ᵛ refl) (type-at σ e' e)
  nearᵛ[] = refl

  elementᵛ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {z : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω type-of T} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    elementᵛ {T = T} {B} {f} {y} z e d [ σ ]ᵛ e' ≡ω elementᵛ {T = T [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (z [ σ ]ᵛ refl) (type-at σ refl e) (type-at σ e' d)
  elementᵛ[] = refl
{-# REWRITE syn-near syn-element element-nearᵛ nearᵛ[] elementᵛ[] #-}

opaque
  unfolding path-of path-near nearᵛ element-nearᵛ elementᵛ[]

  path-ofᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} (z : Tmᵛ Γᵛ C) (e : C ≡ω type-of (Fibreᴷ T B f y)) → D ≡ω Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f (elementᵛ {T = T} {B} {f} {y} z e refl)) y → Tmᵛ Γᵛ D
  path-ofᵛ {T = T} {B} {f} {y} z e d = part₂ᵛ {A = type-of T} {imagesᵛ (type-of T) (type-of B) f y} z (transω e (Fibre-byᵛ T B f y)) d

  syn-path-of : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {z : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f (elementᵛ {T = T} {B} {f} {y} z e refl)) y} →
    ⌊ path-ofᵛ {T = T} {B} {f} {y} z e d ⌋ᵗ ≡ path-of {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B ⌋ᵀ} {⌊ f ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ z ⌋ᵗ (same-types e) (same-types d)
  syn-path-of = refl

  path-nearᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {x : Tmᵛ Γᵛ (type-of T)} {w : Tmᵛ Γᵛ (Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f x) y)} {e e' : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f x) y} →
    path-ofᵛ {T = T} {B} {f} {y} (nearᵛ {T = T} {B} {f} {y} x w e) e' d ≡ω w [ idᵛ ]ᵛ d
  path-nearᵛ = refl

  path-ofᵛ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {z : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω Betweenᵛ (type-of B) (callᵛ {T = type-of T} {type-of B} f (elementᵛ {T = T} {B} {f} {y} z e refl)) y} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    path-ofᵛ {T = T} {B} {f} {y} z e d [ σ ]ᵛ e' ≡ω path-ofᵛ {T = T [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (z [ σ ]ᵛ refl) (type-at σ refl e) (type-at σ e' d)
  path-ofᵛ[] = refl
{-# REWRITE syn-path-of path-nearᵛ path-ofᵛ[] #-}

opaque
  unfolding way-back-at

  way-back-atᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω type-of (Fibreᴷ T B f y) → Int ⌊ Γᵛ ⌋ → D ≡ω type-of B → Tmᵛ Γᵛ D
  way-back-atᵛ {T = T} {B} {f} {y} z e k d = atᵛ {A = type-of B} {callᵛ {T = type-of T} {type-of B} f (elementᵛ {T = T} {B} {f} {y} z e refl)} {y} (path-ofᵛ {T = T} {B} {f} {y} z e refl) refl (opposite k) d

  syn-way-back-at : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {z : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Fibreᴷ T B f y)} {k : Int ⌊ Γᵛ ⌋} {d : D ≡ω type-of B} →
    ⌊ way-back-atᵛ {T = T} {B} {f} {y} z e k d ⌋ᵗ ≡ way-back-at {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B ⌋ᵀ} {⌊ f ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ z ⌋ᵗ (same-types e) k (same-types d)
  syn-way-back-at = refl

  way-back-startᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {z : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω type-of B} → way-back-atᵛ {T = T} {B} {f} {y} z e start d ≡ω y [ idᵛ ]ᵛ d
  way-back-startᵛ = refl

  way-back-finishᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {z : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω type-of B} → way-back-atᵛ {T = T} {B} {f} {y} z e finish d ≡ω callᵛ {T = type-of T} {type-of B} f (elementᵛ {T = T} {B} {f} {y} z e refl) [ idᵛ ]ᵛ d
  way-back-finishᵛ = refl

  way-back-atᵛ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {z : Tmᵛ Γᵛ C} {e : C ≡ω type-of (Fibreᴷ T B f y)} {k : Int ⌊ Γᵛ ⌋} {d : D ≡ω type-of B} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    way-back-atᵛ {T = T} {B} {f} {y} z e k d [ σ ]ᵛ e' ≡ω way-back-atᵛ {T = T [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (z [ σ ]ᵛ refl) (type-at σ refl e) (k [ ⌊ σ ⌋ˢ ]I) (type-at σ e' d)
  way-back-atᵛ[] = refl

  exactlyᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C : Tyᵛ Γᵛ i} (x : Tmᵛ Γᵛ (type-of T)) → callᵛ {T = type-of T} {type-of B} f x ≡ω y → C ≡ω type-of (Fibreᴷ T B f y) → Tmᵛ Γᵛ C
  exactlyᵛ {T = T} {B} {f} {y} x h e = nearᵛ {T = T} {B} {f} {y} x (line-to-pathᵛ {A = type-of B} {callᵛ {T = type-of T} {type-of B} f x} {y} (y [ pIᵛ ]ᵛ refl) (symω h) refl refl) e

  syn-exactly : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C : Tyᵛ Γᵛ i} {x : Tmᵛ Γᵛ (type-of T)} {h : callᵛ {T = type-of T} {type-of B} f x ≡ω y} {e : C ≡ω type-of (Fibreᴷ T B f y)} → ⌊ exactlyᵛ {T = T} {B} {f} {y} x h e ⌋ᵗ ≡ exactly {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B ⌋ᵀ} {⌊ f ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ x ⌋ᵗ (same-terms h) (same-types e)
  syn-exactly = refl

  exactlyᵛ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C : Tyᵛ Γᵛ i} {x : Tmᵛ Γᵛ (type-of T)} {h : callᵛ {T = type-of T} {type-of B} f x ≡ω y} {e : C ≡ω type-of (Fibreᴷ T B f y)} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω C [ σ ]ᵛᵀ} →
    exactlyᵛ {T = T} {B} {f} {y} x h e [ σ ]ᵛ e' ≡ω exactlyᵛ {T = T [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (x [ σ ]ᵛ refl) (moved-terms σ h) (type-at σ e' e)
  exactlyᵛ[] = refl

  element-exactlyᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {x : Tmᵛ Γᵛ (type-of T)} {h : callᵛ {T = type-of T} {type-of B} f x ≡ω y} {e e' : C ≡ω type-of (Fibreᴷ T B f y)} {d : D ≡ω type-of T} → elementᵛ {T = T} {B} {f} {y} (exactlyᵛ {T = T} {B} {f} {y} x h e) e' d ≡ω x [ idᵛ ]ᵛ d
  element-exactlyᵛ = refl

  way-exactlyᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {C D : Tyᵛ Γᵛ i} {x : Tmᵛ Γᵛ (type-of T)} {h : callᵛ {T = type-of T} {type-of B} f x ≡ω y} {e e' : C ≡ω type-of (Fibreᴷ T B f y)} {k : Int ⌊ Γᵛ ⌋} {d : D ≡ω type-of B} →
    way-back-atᵛ {T = T} {B} {f} {y} (exactlyᵛ {T = T} {B} {f} {y} x h e) e' k d ≡ω y [ idᵛ ]ᵛ d
  way-exactlyᵛ = refl
{-# REWRITE syn-way-back-at way-back-startᵛ way-back-finishᵛ way-back-atᵛ[] syn-exactly exactlyᵛ[] element-exactlyᵛ way-exactlyᵛ #-}

-- The way of an element that is taken to y itself stays at y.
way-of-exactᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {z : Tmᵛ Γᵛ (type-of (Fibreᴷ T B f y))} {x : Tmᵛ Γᵛ (type-of T)} {h : callᵛ {T = type-of T} {type-of B} f x ≡ω y} →
  z ≡ω exactlyᵛ {T = T} {B} {f} {y} x h refl → (k : Int ⌊ Γᵛ ⌋) → way-back-atᵛ {T = T} {B} {f} {y} z refl k refl ≡ω y
way-of-exactᵛ refl k = refl

opaque
  unfolding way-back

  -- The line of all places on that way
  way-backᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} (z : Tmᵛ Γᵛ (type-of (Fibreᴷ T B f y))) → Tmᵛ (Γᵛ ▷Iᵛ) (type-of B [ pIᵛ ]ᵛᵀ)
  way-backᵛ {T = T} {B} {f} {y} z = way-back-atᵛ {T = T [ pIᵛ ]ᴷᵛ} {B [ pIᵛ ]ᴷᵛ} {f [ pIᵛ ]ᵛ refl} {y [ pIᵛ ]ᵛ refl} (z [ pIᵛ ]ᵛ refl) refl qI refl

  syn-way-back : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} (z : Tmᵛ Γᵛ (type-of (Fibreᴷ T B f y))) → ⌊ way-backᵛ {T = T} {B} {f} {y} z ⌋ᵗ ≡ way-back {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B ⌋ᵀ} {⌊ f ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ z ⌋ᵗ
  syn-way-back z = refl

  way-back-placeᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} (z : Tmᵛ Γᵛ (type-of (Fibreᴷ T B f y))) (σ : Subᵛ Δᵛ Γᵛ) (k : Int ⌊ Δᵛ ⌋) → way-backᵛ {T = T} {B} {f} {y} z [ σ ,Iᵛ k ]ᵛ refl ≡ω
    way-back-atᵛ {T = T [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (z [ σ ]ᵛ refl) refl k refl
  way-back-placeᵛ z σ k = refl

  way-back-movedᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} (z : Tmᵛ Γᵛ (type-of (Fibreᴷ T B f y))) (σ : Subᵛ Δᵛ Γᵛ) → way-backᵛ {T = T} {B} {f} {y} z [ σ ↑Iᵛ ]ᵛ refl ≡ω way-backᵛ {T = T [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (z [ σ ]ᵛ refl)
  way-back-movedᵛ z σ = refl

  way-back-beginsᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} (z : Tmᵛ Γᵛ (type-of (Fibreᴷ T B f y))) → way-backᵛ {T = T} {B} {f} {y} z [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω y
  way-back-beginsᵛ z = refl

  way-back-endsᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} (z : Tmᵛ Γᵛ (type-of (Fibreᴷ T B f y))) → way-backᵛ {T = T} {B} {f} {y} z [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω callᵛ {T = type-of T} {type-of B} f (elementᵛ {T = T} {B} {f} {y} z refl refl)
  way-back-endsᵛ z = refl

same-exactlyᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {x x' : Tmᵛ Γᵛ (type-of T)} → x ≡ω x' → (h : callᵛ {T = type-of T} {type-of B} f x ≡ω y) (h' : callᵛ {T = type-of T} {type-of B} f x' ≡ω y) → exactlyᵛ {T = T} {B} {f} {y} x h refl ≡ω exactlyᵛ {T = T} {B} {f} {y} x' h' refl
same-exactlyᵛ refl h h' = refl
