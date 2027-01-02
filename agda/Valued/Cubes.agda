module Valued.Cubes (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.KanArrows Variables using (yo; yo-self)
open import Valued.Contexts Variables

-- A cube as a context. A substitution into it is given by its places alone.
opaque
  unfolding pᵛ

  yoᵛ : Cube → Conᵛ
  yoᵛ Ψ = both (cube Ψ) (yo Ψ)

  syn-yo : {Ψ : Cube} → ⌊ yoᵛ Ψ ⌋ ≡ cube Ψ
  syn-yo = refl
{-# REWRITE syn-yo #-}

opaque
  unfolding yoᵛ

  onᵛ : {Ψ : Cube} → Sub ⌊ Γᵛ ⌋ (cube Ψ) → Subᵛ Γᵛ (yoᵛ Ψ)
  onᵛ σ = both σ (sub (λ _ _ _ → tt) (λ _ _ _ _ _ → refl))

  syn-on : {Ψ : Cube} {σ : Sub ⌊ Γᵛ ⌋ (cube Ψ)} → ⌊ onᵛ {Γᵛ} {Ψ} σ ⌋ˢ ≡ σ
  syn-on = refl
{-# REWRITE syn-on #-}

opaque
  unfolding onᵛ

  on-∘ : {Ψ : Cube} {σ : Sub ⌊ Γᵛ ⌋ (cube Ψ)} {δ : Subᵛ Δᵛ Γᵛ} → onᵛ {Γᵛ} {Ψ} σ ∘ᵛ δ ≡ω onᵛ {Δᵛ} {Ψ} (σ ∘ ⌊ δ ⌋ˢ)
  on-∘ = refl
  on-id : {Ψ : Cube} → onᵛ {yoᵛ Ψ} {Ψ} id ≡ω idᵛ
  on-id = refl
{-# REWRITE on-∘ on-id #-}

variable
  Ψ Φ Φ' : Cube

-- What a term over a cube has to satisfy
opaque
  unfolding onᵛ

  Holdsᵛ : (A : Tyᵛ (yoᵛ Ψ) i) → Tm (cube Ψ) ⌊ A ⌋ᵀ → Set (lev i)
  Holdsᵛ {Ψ = Ψ} A t = of (Whole-ty.val A) Ψ id (yo-self id) t

opaque
  unfolding Holdsᵛ

  shiftᵛ : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) → Holdsᵛ A t → (δ : Φ ⇒ Ψ) → Holdsᵛ (A [ onᵛ δ ]ᵛᵀ) (t [ δ ] refl)
  shiftᵛ {Ψ = Ψ} {Φ = Φ} A t v δ = of-shift (Whole-ty.val A) Ψ id (yo-self id) t v Φ δ

  tmᵛ : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) → Holdsᵛ A t → Tmᵛ (yoᵛ Ψ) A
  tmᵛ {Ψ = Ψ} A t v = both t (tm (λ Φ ρ _ → of-shift (Whole-ty.val A) Ψ id (yo-self id) t v Φ ρ) (λ Φ ρ _ Φ' ρ' → of-∘ (Whole-ty.val A) Ψ id (yo-self id) t v Φ ρ Φ' ρ'))

  atᵛ : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ) A) → Holdsᵛ A ⌊ t ⌋ᵗ
  atᵛ {Ψ = Ψ} A t = value (Whole-tm.val t) Ψ id (yo-self id)

  syn-tm : {A : Tyᵛ (yoᵛ Ψ) i} {t : Tm (cube Ψ) ⌊ A ⌋ᵀ} {v : Holdsᵛ A t} → ⌊ tmᵛ A t v ⌋ᵗ ≡ t
  syn-tm = refl
{-# REWRITE syn-tm #-}

opaque
  unfolding shiftᵛ

  at-tm : {A : Tyᵛ (yoᵛ Ψ) i} {t : Tm (cube Ψ) ⌊ A ⌋ᵀ} {v : Holdsᵛ A t} → atᵛ A (tmᵛ A t v) ≡ v
  at-tm {Ψ = Ψ} {A = A} {t} {v} = of-id (Whole-ty.val A) Ψ id (yo-self id) t v

  tm-shift : {A : Tyᵛ (yoᵛ Ψ) i} {t : Tm (cube Ψ) ⌊ A ⌋ᵀ} {v : Holdsᵛ A t} {δ : Φ ⇒ Ψ} {X : Tyᵛ (yoᵛ Φ) i} {e : X ≡ω A [ onᵛ δ ]ᵛᵀ} →
    tmᵛ A t v [ onᵛ δ ]ᵛ e ≡ω tmᵛ (A [ onᵛ δ ]ᵛᵀ) (t [ δ ] refl) (shiftᵛ A t v δ) [ idᵛ ]ᵛ e
  tm-shift {Ψ = Ψ} {A = A} {t} {v} {δ} {e = refl} = same-values (tm-equal _ _ λ Φ' ρ _ → sym (of-∘ (Whole-ty.val A) Ψ id (yo-self id) t v _ δ Φ' ρ))
    where
    same-values : ∀ {Γ i} {A : Whole-ty Γ i} {t : Tm (Whole-con.syn Γ) (Whole-ty.syn A)} {v w : Tmᴹ (Whole-con.val Γ) (Whole-ty.val A) t} → v ≡ω w → _≡ω_ {A = Whole-tm Γ A} (both t v) (both t w)
    same-values refl = refl

  at-shift : {A : Tyᵛ (yoᵛ Ψ) i} (t : Tmᵛ (yoᵛ Ψ) A) (δ : Φ ⇒ Ψ) → shiftᵛ A ⌊ t ⌋ᵗ (atᵛ A t) δ ≡ atᵛ (A [ onᵛ δ ]ᵛᵀ) (t [ onᵛ δ ]ᵛ refl)
  at-shift {Ψ = Ψ} t δ = value-shift (Whole-tm.val t) Ψ id (yo-self id) _ δ
{-# REWRITE at-tm tm-shift #-}

-- What is said about a type over a cube
opaque
  unfolding shiftᵛ

  saysᵛ : (A : Tyᵛ (yoᵛ Ψ) i) → Local Ψ i ⌊ A ⌋ᵀ
  saysᵛ A = here (Whole-ty.val A) (yo-self id)

  holds-says : {A : Tyᵛ (yoᵛ Ψ) i} {ρ : Φ ⇒ Ψ} {t : Tm (cube Φ) (⌊ A ⌋ᵀ [ ρ ]T)} → holds (saysᵛ A) Φ ρ t ≡ Holdsᵛ (A [ onᵛ ρ ]ᵛᵀ) t
  holds-says = refl
{-# REWRITE holds-says #-}

opaque
  unfolding saysᵛ

  shift-says : {A : Tyᵛ (yoᵛ Ψ) i} {ρ : Φ ⇒ Ψ} {t : Tm (cube Φ) (⌊ A ⌋ᵀ [ ρ ]T)} {v : Holdsᵛ (A [ onᵛ ρ ]ᵛᵀ) t} {δ : Φ' ⇒ Φ} →
    shift (saysᵛ A) Φ ρ t v Φ' δ ≡ shiftᵛ (A [ onᵛ ρ ]ᵛᵀ) t v δ
  shift-says = refl
{-# REWRITE shift-says #-}
