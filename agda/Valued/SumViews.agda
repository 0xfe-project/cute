module Valued.SumViews where

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open import Model.Sorts using (Σω; _,_)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Cubes.Decisions using (⊥ᵖ)
open import Cubes.KanArrows using (yo; yo-self)
open import Cubes.Sums using (Either; from-inl; from-inr; either-shift; Sumᶜ; inlᶜ; inrᶜ)
open import Valued.Contexts
open import Valued.Moves using (whole-tm)
open import Valued.Cubes
open import Valued.Sums

-- An element of a sum over a cube comes from one of the two types.
data View {Φ : Cube} (A B : Tyᵛ (yoᵛ Φ) i) (t : Tmᵛ (yoᵛ Φ) (Sumᵛ A B)) : Setω where
  from-left : (a : Tmᵛ (yoᵛ Φ) A) → inlᵛ {A = A} {B} a refl ≡ω t → View A B t
  from-right : (a : Tmᵛ (yoᵛ Φ) B) → inrᵛ {A = A} {B} a refl ≡ω t → View A B t

data Side : Set where
  first-side second-side : Side

sides-apart : first-side ≡ second-side → ⊥ᵖ
sides-apart ()

side-of : {Ψ : Cube} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {u : Tm (cube Ψ) (Sum A B)} → Either L K u → Side
side-of (from-inl g) = first-side
side-of (from-inr g) = second-side

nothingω : ∀ {A : Setω} {x y : A} → ⊥ᵖ → x ≡ω y
nothingω ()

module _ {Φ : Cube} where
  private
    W : Whole-con
    W = both (cube Φ) (yo Φ)

    said-of : (A : Whole-ty W i) → Local Φ i (Whole-ty.syn A)
    said-of A = here (Whole-ty.val A) (yo-self id)

  from-good : (A : Whole-ty W i) {t : Tm (cube Φ) (Whole-ty.syn A)} → Good (said-of A) t → Whole-tm W A
  from-good A {t} g = both t (tm (λ Ψ ρ _ → val g Ψ ρ) (λ Ψ ρ _ Φ ρ' → val-shift g Ψ ρ Φ ρ'))

  module _ (A B : Whole-ty W i) where
    sum : Whole-ty W i
    sum = both (Sum (Whole-ty.syn A) (Whole-ty.syn B)) (Sumᶜ (Whole-ty.val A) (Whole-ty.val B))

    first : Whole-tm W A → Whole-tm W sum
    first a = both (inl (Whole-tm.syn a) refl) (inlᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} (Whole-tm.val a))

    second : Whole-tm W B → Whole-tm W sum
    second b = both (inr (Whole-tm.syn b) refl) (inrᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} (Whole-tm.val b))

    comes-from : {R : Setω} (t : Whole-tm W sum) → ((a : Whole-tm W A) → first a ≡ω t → R) → ((b : Whole-tm W B) → second b ≡ω t → R) → R
    comes-from {R} (both u uᴹ) = found (value uᴹ Φ id (yo-self id)) λ Ψ ρ → value-shift uᴹ Φ id (yo-self id) Ψ ρ
      where
      found : ∀ {u} {uᴹ : Tmᴹ (yo Φ) (Whole-ty.val sum) u} (v : Either (said-of A) (said-of B) u) → (∀ Ψ (ρ : Ψ ⇒ Φ) → either-shift v Ψ ρ ≡ value uᴹ Ψ ρ (yo-self ρ)) →
        ((a : Whole-tm W A) → first a ≡ω both u uᴹ → R) → ((b : Whole-tm W B) → second b ≡ω both u uᴹ → R) → R
      found (from-inl g) e l r = l (from-good A g) (whole-tm (congω (_ ,_) (tm-equal _ _ λ Ψ ρ x → e Ψ ρ)))
      found (from-inr g) e l r = r (from-good B g) (whole-tm (congω (_ ,_) (tm-equal _ _ λ Ψ ρ x → e Ψ ρ)))

    which-side : Whole-tm W sum → Side
    which-side t = side-of (value (Whole-tm.val t) Φ id (yo-self id))

side-equal : ∀ {A : Setω} (f : A → Side) {x y : A} → x ≡ω y → f x ≡ f y
side-equal f refl = refl

opaque
  unfolding yoᵛ leftᵛ rightᵛ

  viewᵛ : {A B : Tyᵛ (yoᵛ Φ) i} (t : Tmᵛ (yoᵛ Φ) (Sumᵛ A B)) → View A B t
  viewᵛ {A = A} {B} t = comes-from A B t from-left from-right

  apart : {A B : Tyᵛ (yoᵛ Φ) i} {a : Tmᵛ (yoᵛ Φ) A} {b : Tmᵛ (yoᵛ Φ) B} → inlᵛ {A = A} {B} a refl ≡ω inrᵛ {A = A} {B} b refl → ⊥ᵖ
  apart {A = A} {B} e = sides-apart (side-equal (which-side A B) e)

module _ {A B : Tyᵛ (yoᵛ Φ) i} {t : Tmᵛ (yoᵛ Φ) (Sumᵛ A B)} where
  one-left : {a a' : Tmᵛ (yoᵛ Φ) A} (e : inlᵛ {A = A} {B} a refl ≡ω t) (e' : inlᵛ {A = A} {B} a' refl ≡ω t) → from-left a e ≡ω from-left a' e'
  one-left {a} e e' = same (congω (λ v → leftᵛ A B a v refl) (transω e (symω e'))) e e'
    where
    same : ∀ {a a'} → a ≡ω a' → ∀ e e' → from-left {A = A} {B} {t} a e ≡ω from-left a' e'
    same refl e e' = refl

  one-right : {a a' : Tmᵛ (yoᵛ Φ) B} (e : inrᵛ {A = A} {B} a refl ≡ω t) (e' : inrᵛ {A = A} {B} a' refl ≡ω t) → from-right a e ≡ω from-right a' e'
  one-right {a} e e' = same (congω (λ v → rightᵛ A B a v refl) (transω e (symω e'))) e e'
    where
    same : ∀ {a a'} → a ≡ω a' → ∀ e e' → from-right {A = A} {B} {t} a e ≡ω from-right a' e'
    same refl e e' = refl

  one-view : (v w : View A B t) → v ≡ω w
  one-view (from-left a e) (from-left a' e') = one-left e e'
  one-view (from-left a e) (from-right a' e') = nothingω (apart (transω e (symω e')))
  one-view (from-right a e) (from-left a' e') = nothingω (apart (transω e' (symω e)))
  one-view (from-right a e) (from-right a' e') = one-right e e'

moved-view : {A B : Tyᵛ (yoᵛ Φ) i} {t : Tmᵛ (yoᵛ Φ) (Sumᵛ A B)} → View A B t → (σ : Subᵛ (yoᵛ Φ') (yoᵛ Φ)) → View (A [ σ ]ᵛᵀ) (B [ σ ]ᵛᵀ) (t [ σ ]ᵛ refl)
moved-view (from-left a e) σ = from-left (a [ σ ]ᵛ refl) (congω (_[ σ ]ᵛ refl) e)
moved-view (from-right a e) σ = from-right (a [ σ ]ᵛ refl) (congω (_[ σ ]ᵛ refl) e)
