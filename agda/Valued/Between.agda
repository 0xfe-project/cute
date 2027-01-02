import Cubes.Decisions

module Valued.Between (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Terms.Equivalences
open import Terms.Between
open import Valued.Contexts Variables
open import Valued.Functions Variables
open import Valued.Pairs Variables
open import Valued.Paths Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions

-- Paths between two elements of one type together with their values
opaque
  unfolding Between

  Betweenᵛ : (A : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ A → Tmᵛ Γᵛ A → Tyᵛ Γᵛ i
  Betweenᵛ A x y = Pathᵛ (A [ pIᵛ ]ᵛᵀ) x y

  Betweenᵛ-is : (A : Tyᵛ Γᵛ i) (x y : Tmᵛ Γᵛ A) → Betweenᵛ A x y ≡ω Pathᵛ (A [ pIᵛ ]ᵛᵀ) x y
  Betweenᵛ-is A x y = refl

  syn-Between : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} → ⌊ Betweenᵛ A x y ⌋ᵀ ≡ Between ⌊ A ⌋ᵀ ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ
  syn-Between = refl

  Betweenᵛ[] : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {σ : Subᵛ Δᵛ Γᵛ} → Betweenᵛ A x y [ σ ]ᵛᵀ ≡ω Betweenᵛ (A [ σ ]ᵛᵀ) (x [ σ ]ᵛ refl) (y [ σ ]ᵛ refl)
  Betweenᵛ[] = refl
{-# REWRITE syn-Between Betweenᵛ[] #-}

opaque
  unfolding at Betweenᵛ

  atᵛ : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω Betweenᵛ A x y → Int ⌊ Γᵛ ⌋ → D ≡ω A → Tmᵛ Γᵛ D
  atᵛ {A = A} {x} {y} t e k d = pointᵛ {A = A [ pIᵛ ]ᵛᵀ} {x} {y} t e k d

  line-to-pathᵛ : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C : Tyᵛ Γᵛ i} (l : Tmᵛ (Γᵛ ▷Iᵛ) (A [ pIᵛ ]ᵛᵀ)) → l [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x → l [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y → C ≡ω Betweenᵛ A x y → Tmᵛ Γᵛ C
  line-to-pathᵛ {A = A} {x} {y} l a b e = alongᵛ {A = A [ pIᵛ ]ᵛᵀ} {x} {y} l a b e

  syn-at : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Betweenᵛ A x y} {k : Int ⌊ Γᵛ ⌋} {d : D ≡ω A} →
    ⌊ atᵛ {A = A} {x} {y} t e k d ⌋ᵗ ≡ at {A = ⌊ A ⌋ᵀ} {⌊ x ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ t ⌋ᵗ (same-types e) k (same-types d)
  syn-at = refl

  syn-line-to-path : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C : Tyᵛ Γᵛ i} {l : Tmᵛ (Γᵛ ▷Iᵛ) (A [ pIᵛ ]ᵛᵀ)} {a : l [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x} {b : l [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y} {e : C ≡ω Betweenᵛ A x y} →
    ⌊ line-to-pathᵛ {A = A} {x} {y} l a b e ⌋ᵗ ≡ line-to-path {A = ⌊ A ⌋ᵀ} {⌊ x ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ l ⌋ᵗ (same-terms a) (same-terms b) (same-types e)
  syn-line-to-path = refl

  at-startᵛ : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Betweenᵛ A x y} {d : D ≡ω A} → atᵛ {A = A} {x} {y} t e start d ≡ω x [ idᵛ ]ᵛ d
  at-startᵛ = refl

  at-finishᵛ : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Betweenᵛ A x y} {d : D ≡ω A} → atᵛ {A = A} {x} {y} t e finish d ≡ω y [ idᵛ ]ᵛ d
  at-finishᵛ = refl

  at-lineᵛ : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C D : Tyᵛ Γᵛ i} {l : Tmᵛ (Γᵛ ▷Iᵛ) (A [ pIᵛ ]ᵛᵀ)} {a : l [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x} {b : l [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y} {e e' : C ≡ω Betweenᵛ A x y} {k : Int ⌊ Γᵛ ⌋} {d : D ≡ω A} →
    atᵛ {A = A} {x} {y} (line-to-pathᵛ {A = A} {x} {y} l a b e) e' k d ≡ω l [ ⟨ k ⟩Iᵛ ]ᵛ d
  at-lineᵛ = refl

  atᵛ[] : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Betweenᵛ A x y} {k : Int ⌊ Γᵛ ⌋} {d : D ≡ω A} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    atᵛ {A = A} {x} {y} t e k d [ σ ]ᵛ e' ≡ω atᵛ {A = A [ σ ]ᵛᵀ} {x [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (t [ σ ]ᵛ refl) (type-at σ refl e) (k [ ⌊ σ ⌋ˢ ]I) (type-at σ e' d)
  atᵛ[] = refl

  line-to-pathᵛ[] : {A : Tyᵛ Γᵛ i} {x y : Tmᵛ Γᵛ A} {C : Tyᵛ Γᵛ i} {l : Tmᵛ (Γᵛ ▷Iᵛ) (A [ pIᵛ ]ᵛᵀ)} {a : l [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x} {b : l [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y} {e : C ≡ω Betweenᵛ A x y} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω C [ σ ]ᵛᵀ} →
    line-to-pathᵛ {A = A} {x} {y} l a b e [ σ ]ᵛ e' ≡ω
    line-to-pathᵛ {A = A [ σ ]ᵛᵀ} {x [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (l [ σ ↑Iᵛ ]ᵛ refl) (moved-terms σ a) (moved-terms σ b) (type-at σ e' e)
  line-to-pathᵛ[] = refl
{-# REWRITE syn-at syn-line-to-path at-startᵛ at-finishᵛ at-lineᵛ atᵛ[] line-to-pathᵛ[] #-}

imagesᵛ : (T B : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ T B) → Tmᵛ Γᵛ B → Tyᵛ (Γᵛ ▷ᵛ T) i
imagesᵛ T B f y = Betweenᵛ (B [ pᵛ ]ᵛᵀ) (callᵛ {T = T [ pᵛ ]ᵛᵀ} {B [ pᵛ ]ᵛᵀ} (f [ pᵛ ]ᵛ refl) (qᵛ refl)) (y [ pᵛ ]ᵛ refl)

opaque
  unfolding path-to

  Contractsᵛ : (F : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ F → Tyᵛ Γᵛ i
  Contractsᵛ F c = Πᵛ F (Betweenᵛ (F [ pᵛ ]ᵛᵀ) (c [ pᵛ ]ᵛ refl) (qᵛ refl))

  syn-Contracts : {F : Tyᵛ Γᵛ i} {c : Tmᵛ Γᵛ F} → ⌊ Contractsᵛ F c ⌋ᵀ ≡ Contracts ⌊ F ⌋ᵀ ⌊ c ⌋ᵗ
  syn-Contracts = refl

  Contractsᵛ[] : {F : Tyᵛ Γᵛ i} {c : Tmᵛ Γᵛ F} {σ : Subᵛ Δᵛ Γᵛ} → Contractsᵛ F c [ σ ]ᵛᵀ ≡ω Contractsᵛ (F [ σ ]ᵛᵀ) (c [ σ ]ᵛ refl)
  Contractsᵛ[] = refl
{-# REWRITE syn-Contracts Contractsᵛ[] #-}

opaque
  unfolding path-to Contractsᵛ

  path-toᵛ : {F : Tyᵛ Γᵛ i} {c : Tmᵛ Γᵛ F} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω Contractsᵛ F c → (z : Tmᵛ Γᵛ F) → D ≡ω Betweenᵛ F c z → Tmᵛ Γᵛ D
  path-toᵛ {F = F} {c} s e z d = appᵛ {A = F} {Betweenᵛ (F [ pᵛ ]ᵛᵀ) (c [ pᵛ ]ᵛ refl) (qᵛ refl)} s e z d

  syn-path-to : {F : Tyᵛ Γᵛ i} {c : Tmᵛ Γᵛ F} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω Contractsᵛ F c} {z : Tmᵛ Γᵛ F} {d : D ≡ω Betweenᵛ F c z} →
    ⌊ path-toᵛ {F = F} {c} s e z d ⌋ᵗ ≡ path-to {F = ⌊ F ⌋ᵀ} {⌊ c ⌋ᵗ} ⌊ s ⌋ᵗ (same-types e) ⌊ z ⌋ᵗ (same-types d)
  syn-path-to = refl

  path-toᵛ[] : {F : Tyᵛ Γᵛ i} {c : Tmᵛ Γᵛ F} {C D : Tyᵛ Γᵛ i} {s : Tmᵛ Γᵛ C} {e : C ≡ω Contractsᵛ F c} {z : Tmᵛ Γᵛ F} {d : D ≡ω Betweenᵛ F c z} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    path-toᵛ {F = F} {c} s e z d [ σ ]ᵛ e' ≡ω path-toᵛ {F = F [ σ ]ᵛᵀ} {c [ σ ]ᵛ refl} (s [ σ ]ᵛ refl) (type-at σ refl e) (z [ σ ]ᵛ refl) (type-at σ e' d)
  path-toᵛ[] = refl
{-# REWRITE syn-path-to path-toᵛ[] #-}

contractionᵛ : (F : Tyᵛ Γᵛ i) → Tyᵛ (Γᵛ ▷ᵛ F) i
contractionᵛ F = Contractsᵛ (F [ pᵛ ]ᵛᵀ) (qᵛ refl)

opaque
  unfolding Betweenᵛ Contractsᵛ

  Fibre-byᵛ : (T B : Kan Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))) (y : Tmᵛ Γᵛ (type-of B)) → type-of (Fibreᴷ T B f y) ≡ω Σᵛ (type-of T) (imagesᵛ (type-of T) (type-of B) f y)
  Fibre-byᵛ T B f y = congω type-of (Fibreᴷ-is T B f y)

  Single-byᵛ : (F : Kan Γᵛ i) → type-of (Singleᴷ F) ≡ω Σᵛ (type-of F) (contractionᵛ (type-of F))
  Single-byᵛ F = congω type-of (Singleᴷ-is F)
