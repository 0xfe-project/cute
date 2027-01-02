module Valued.Paths (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Paths
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Points Variables
open import Valued.Contexts Variables
open import Valued.Moves Variables using (whole-tm)
open import Valued.Joins Variables using (tm-parts; same-terms; moved-terms)

opaque
  unfolding pIᵛ

  Pathᵛ : (A : Tyᵛ (Γᵛ ▷Iᵛ) i) → Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ) → Tyᵛ Γᵛ i
  Pathᵛ A x y = both (Path (Whole-ty.syn A) (Whole-tm.syn x) (Whole-tm.syn y)) (Pathᶜ (Whole-ty.val A) (Whole-tm.val x) (Whole-tm.val y))

  syn-Path : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} → ⌊ Pathᵛ A x y ⌋ᵀ ≡ Path ⌊ A ⌋ᵀ ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ
  syn-Path = refl
  Path[]ᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {σ : Subᵛ Δᵛ Γᵛ} →
    Pathᵛ A x y [ σ ]ᵛᵀ ≡ω Pathᵛ (A [ σ ↑Iᵛ ]ᵛᵀ) (x [ σ ]ᵛ refl) (y [ σ ]ᵛ refl)
  Path[]ᵛ = refl
{-# REWRITE syn-Path Path[]ᵛ #-}

opaque
  unfolding Pathᵛ along-of point-of

  alongᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C : Tyᵛ Γᵛ i} (t : Tmᵛ (Γᵛ ▷Iᵛ) A) →
    t [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x → t [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y → C ≡ω Pathᵛ A x y → Tmᵛ Γᵛ C
  alongᵛ {A = A} {x} {y} {C} t a b e = both (along {A = Whole-ty.syn A} {Whole-tm.syn x} {Whole-tm.syn y} (Whole-tm.syn t) (same-terms a) (same-terms b) (same-types e))
    (along-of {Aᴹ = Whole-ty.val A} {xᴹ = Whole-tm.val x} {Whole-tm.val y} (Whole-tm.val t) {Cᴹ = Whole-ty.val C} (tm-parts a) (tm-parts b) (is-type e))

  pointᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω Pathᵛ A x y → (r : Int ⌊ Γᵛ ⌋) → D ≡ω A [ ⟨ r ⟩Iᵛ ]ᵛᵀ → Tmᵛ Γᵛ D
  pointᵛ {A = A} {x} {y} {C} {D} t e r d = both (point {A = Whole-ty.syn A} {Whole-tm.syn x} {Whole-tm.syn y} (Whole-tm.syn t) (same-types e) r (same-types d))
    (point-of {Aᴹ = Whole-ty.val A} {xᴹ = Whole-tm.val x} {Whole-tm.val y} {Cᴹ = Whole-ty.val C} {Dᴹ = Whole-ty.val D} {r} (Whole-tm.val t) (is-type e) int (is-type d))

  syn-along : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C : Tyᵛ Γᵛ i} {t : Tmᵛ (Γᵛ ▷Iᵛ) A} {a : t [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x} {b : t [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y} {e : C ≡ω Pathᵛ A x y} →
    ⌊ alongᵛ {A = A} {x} {y} t a b e ⌋ᵗ ≡ along {A = ⌊ A ⌋ᵀ} {⌊ x ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ t ⌋ᵗ (same-terms a) (same-terms b) (same-types e)
  syn-along = refl
  syn-point : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Pathᵛ A x y} {r : Int ⌊ Γᵛ ⌋} {d : D ≡ω A [ ⟨ r ⟩Iᵛ ]ᵛᵀ} →
    ⌊ pointᵛ {A = A} {x} {y} t e r d ⌋ᵗ ≡ point {A = ⌊ A ⌋ᵀ} {⌊ x ⌋ᵗ} {⌊ y ⌋ᵗ} ⌊ t ⌋ᵗ (same-types e) r (same-types d)
  syn-point = refl
  along[]ᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C : Tyᵛ Γᵛ i} {t : Tmᵛ (Γᵛ ▷Iᵛ) A} {a : t [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x} {b : t [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y} {e : C ≡ω Pathᵛ A x y}
    {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω C [ σ ]ᵛᵀ} →
    alongᵛ {A = A} {x} {y} t a b e [ σ ]ᵛ e' ≡ω alongᵛ {A = A [ σ ↑Iᵛ ]ᵛᵀ} {x [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (t [ σ ↑Iᵛ ]ᵛ refl) (moved-terms σ a) (moved-terms σ b) (type-at σ e' e)
  along[]ᵛ {a = refl} {refl} {refl} {e' = refl} = refl
  point[]ᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Pathᵛ A x y} {r : Int ⌊ Γᵛ ⌋} {d : D ≡ω A [ ⟨ r ⟩Iᵛ ]ᵛᵀ}
    {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    pointᵛ {A = A} {x} {y} t e r d [ σ ]ᵛ e' ≡ω pointᵛ {A = A [ σ ↑Iᵛ ]ᵛᵀ} {x [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (t [ σ ]ᵛ refl) (type-at σ refl e) (r [ ⌊ σ ⌋ˢ ]I) (type-at σ e' d)
  point[]ᵛ {e = refl} {d = refl} {e' = refl} = refl
  Pathβᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ (Γᵛ ▷Iᵛ) A} {a : t [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x} {b : t [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y}
    {e e' : C ≡ω Pathᵛ A x y} {r : Int ⌊ Γᵛ ⌋} {d : D ≡ω A [ ⟨ r ⟩Iᵛ ]ᵛᵀ} → pointᵛ {A = A} {x} {y} (alongᵛ {A = A} {x} {y} t a b e) e' r d ≡ω t [ ⟨ r ⟩Iᵛ ]ᵛ d
  Pathβᵛ {a = refl} {refl} {refl} {d = refl} = refl
{-# REWRITE syn-along syn-point along[]ᵛ point[]ᵛ Pathβᵛ #-}

-- The point of a path at the newest place
at-newest-place : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} → Tmᵛ Γᵛ (Pathᵛ A x y) → Tmᵛ (Γᵛ ▷Iᵛ) A
at-newest-place {A = A} {x} {y} t = pointᵛ {A = A [ pIᵛ ↑Iᵛ ]ᵛᵀ} {x [ pIᵛ ]ᵛ refl} {y [ pIᵛ ]ᵛ refl} (t [ pIᵛ ]ᵛ refl) refl qI refl

same-value : {Γ : Whole-con} {A : Whole-ty Γ i} {t : Tm (Whole-con.syn Γ) (Whole-ty.syn A)} {tᴹ uᴹ : Tmᴹ (Whole-con.val Γ) (Whole-ty.val A) t} → tᴹ ≡ω uᴹ → _≡ω_ {A = Whole-tm Γ A} (both t tᴹ) (both t uᴹ)
same-value refl = refl

opaque
  unfolding alongᵛ

  point-startᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Pathᵛ A x y} {d : D ≡ω A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} →
    pointᵛ {A = A} {x} {y} t e start d ≡ω x [ idᵛ ]ᵛ d
  point-startᵛ {A = A} {x} {y} {C} {D} {t} {e} {d} = same-value (starts {Aᴹ = Whole-ty.val A} {xᴹ = Whole-tm.val x} {Whole-tm.val y} {Cᴹ = Whole-ty.val C} {Whole-ty.val D} (Whole-tm.val t) (is-type e) (is-type d) (is-type d))
  point-finishᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Pathᵛ A x y} {d : D ≡ω A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} →
    pointᵛ {A = A} {x} {y} t e finish d ≡ω y [ idᵛ ]ᵛ d
  point-finishᵛ {A = A} {x} {y} {C} {D} {t} {e} {d} = same-value (finishes {Aᴹ = Whole-ty.val A} {xᴹ = Whole-tm.val x} {Whole-tm.val y} {Cᴹ = Whole-ty.val C} {Whole-ty.val D} (Whole-tm.val t) (is-type e) (is-type d) (is-type d))

  Pathηᵛ : {A : Tyᵛ (Γᵛ ▷Iᵛ) i} {x : Tmᵛ Γᵛ (A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y : Tmᵛ Γᵛ (A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} {t : Tmᵛ Γᵛ (Pathᵛ A x y)} {a : _ ≡ω x} {b : _ ≡ω y} →
    alongᵛ {A = A} {x} {y} (pointᵛ {A = A [ pIᵛ ↑Iᵛ ]ᵛᵀ} {x [ pIᵛ ]ᵛ refl} {y [ pIᵛ ]ᵛ refl} (t [ pIᵛ ]ᵛ refl) refl qI refl) a b refl ≡ω t
  Pathηᵛ {A = A} {x} {y} {t} {a} {b} = whole-tm (through-points {Aᴹ = Whole-ty.val A} {xᴹ = Whole-tm.val x} {Whole-tm.val y} (Whole-tm.val (at-newest-place {A = A} {x} {y} t)) (tm-parts a) (tm-parts b) (Whole-tm.val t) Pathη λ Φ γ z r → refl)
{-# REWRITE point-startᵛ point-finishᵛ #-}
