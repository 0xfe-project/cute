module Valued.Described (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables hiding (says)
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.KanArrows Variables using (yo; yo-self; to-yo)
open import Valued.Contexts Variables
open import Valued.Cubes Variables

-- A type of the language together with what is said about its elements over every cube in its context
record Described (Γ : Conᵛ) (i : Nat) : Setω where
  constructor described
  field
    kind : Ty ⌊ Γ ⌋ i
    says : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) → Tm (cube Ψ) (kind [ ⌊ σ ⌋ˢ ]T) → Set (lev i)
    says-shift : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) t → says Ψ σ t → ∀ Φ (δ : Φ ⇒ Ψ) → says Φ (σ ∘ᵛ onᵛ δ) (t [ δ ] refl)
    says-id : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) t v → says-shift Ψ σ t v Ψ id ≡ v
    says-∘ : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) t v Φ (δ : Φ ⇒ Ψ) Φ' (δ' : Φ' ⇒ Φ) → says-shift Φ (σ ∘ᵛ onᵛ δ) (t [ δ ] refl) (says-shift Ψ σ t v Φ δ) Φ' δ' ≡ says-shift Ψ σ t v Φ' (δ ∘ δ')
open Described public

opaque
  unfolding saysᵛ

  describe : Described Γᵛ i → Tyᵛ Γᵛ i
  describe D = both (kind D) (ty (λ Ψ γ x → says D Ψ (both γ (to-yo x))) (λ Ψ γ x → says-shift D Ψ (both γ (to-yo x))) (λ Ψ γ x → says-id D Ψ (both γ (to-yo x))) (λ Ψ γ x → says-∘ D Ψ (both γ (to-yo x))))

  syn-describe : {D : Described Γᵛ i} → ⌊ describe D ⌋ᵀ ≡ kind D
  syn-describe = refl
  describe-[] : {D : Described Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → describe D [ σ ]ᵛᵀ ≡ω
    describe (described (kind D [ ⌊ σ ⌋ˢ ]T) (λ Ψ δ → says D Ψ (σ ∘ᵛ δ)) (λ Ψ δ → says-shift D Ψ (σ ∘ᵛ δ)) (λ Ψ δ → says-id D Ψ (σ ∘ᵛ δ)) (λ Ψ δ → says-∘ D Ψ (σ ∘ᵛ δ)))
  describe-[] = refl
{-# REWRITE syn-describe describe-[] #-}

opaque
  unfolding describe

  holds-describe : {D : Described (yoᵛ Ψ) i} {t : Tm (cube Ψ) (kind D)} → Holdsᵛ (describe D) t ≡ says D Ψ idᵛ t
  holds-describe = refl
{-# REWRITE holds-describe #-}

opaque
  unfolding describe

  shift-describe : {D : Described (yoᵛ Ψ) i} {t : Tm (cube Ψ) (kind D)} {v : says D Ψ idᵛ t} {δ : Φ ⇒ Ψ} → shiftᵛ (describe D) t v δ ≡ says-shift D Ψ idᵛ t v Φ δ
  shift-describe = refl
{-# REWRITE shift-describe #-}

opaque
  unfolding shiftᵛ

  -- Values stay the same along the identity, and going along two replacements is going along both.
  shift-idᵛ : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) (v : Holdsᵛ A t) → shiftᵛ A t v id ≡ v
  shift-idᵛ {Ψ = Ψ} A t v = of-id (Whole-ty.val A) Ψ id (yo-self id) t v

  shift-∘ᵛ : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) (v : Holdsᵛ A t) (δ : Φ ⇒ Ψ) (δ' : Φ' ⇒ Φ) → shiftᵛ (A [ onᵛ δ ]ᵛᵀ) (t [ δ ] refl) (shiftᵛ A t v δ) δ' ≡ shiftᵛ A t v (δ ∘ δ')
  shift-∘ᵛ {Ψ = Ψ} {Φ = Φ} {Φ' = Φ'} A t v δ δ' = of-∘ (Whole-ty.val A) Ψ id (yo-self id) t v Φ δ Φ' δ'

opaque
  unfolding describe shiftᵛ

  -- Every type is described by what its terms have to satisfy.
  described-again : {A : Tyᵛ Γᵛ i} → A ≡ω describe (described ⌊ A ⌋ᵀ (λ Ψ σ → Holdsᵛ (A [ σ ]ᵛᵀ)) (λ Ψ σ t v Φ δ → shiftᵛ (A [ σ ]ᵛᵀ) t v δ)
    (λ Ψ σ → shift-idᵛ (A [ σ ]ᵛᵀ)) (λ Ψ σ t v Φ δ Φ' δ' → shift-∘ᵛ (A [ σ ]ᵛᵀ) t v δ δ'))
  described-again = refl

module _ {Γ : Conᵛ} {i : Nat} where
  -- What is said about the terms of a type, and how it is moved
  Says : Ty ⌊ Γ ⌋ i → Setω
  Says A = ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) → Tm (cube Ψ) (A [ ⌊ σ ⌋ˢ ]T) → Set (lev i)

  Shifts : (A : Ty ⌊ Γ ⌋ i) → Says A → Setω
  Shifts A S = ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) t → S Ψ σ t → ∀ Φ (δ : Φ ⇒ Ψ) → S Φ (σ ∘ᵛ onᵛ δ) (t [ δ ] refl)

  same-shifts : (A : Ty ⌊ Γ ⌋ i) (S : Says A) {m m' : Shifts A S} → m ≡ω m' → ∀ {a b a' b'} → describe (described A S m a b) ≡ω describe (described A S m' a' b')
  same-shifts A S refl = refl

  same-says : (A : Ty ⌊ Γ ⌋ i) {S S' : Says A} → S ≡ω S' → (m : Shifts A S) (m' : Shifts A S') (h : ∀ Ψ σ t → S Ψ σ t ≡ S' Ψ σ t) →
    (∀ Ψ σ t v Φ δ → carry₀ (λ X _ → X) (m Ψ σ t v Φ δ) (h Φ (σ ∘ᵛ onᵛ δ) (t [ δ ] refl)) ≡ m' Ψ σ t (carry₀ (λ X _ → X) v (h Ψ σ t)) Φ δ) → ∀ {a b a' b'} →
    describe (described A S m a b) ≡ω describe (described A S' m' a' b')
  same-says A {S} refl m m' h k = same-shifts A S {m} {m'} (pointwise-ω λ Ψ → pointwiseω λ σ → pointwise λ t → pointwise λ v → pointwise λ Φ → pointwise λ δ → k Ψ σ t v Φ δ)

  -- Types are equal if they say the same about the same terms.
  describe-same : {A B : Ty ⌊ Γ ⌋ i} (e : A ≡ B) (S : Says A) (S' : Says B) (m : Shifts A S) (m' : Shifts B S') (h : ∀ Ψ σ t → S Ψ σ t ≡ S' Ψ σ (t [ id ] sym (cong (_[ ⌊ σ ⌋ˢ ]T) e))) →
    (∀ Ψ σ t v Φ δ → carry₀ (λ X _ → X) (m Ψ σ t v Φ δ) (h Φ (σ ∘ᵛ onᵛ δ) (t [ δ ] refl)) ≡ m' Ψ σ (t [ id ] sym (cong (_[ ⌊ σ ⌋ˢ ]T) e)) (carry₀ (λ X _ → X) v (h Ψ σ t)) Φ δ) → ∀ {a b a' b'} →
    describe (described A S m a b) ≡ω describe (described B S' m' a' b')
  describe-same {A} refl S S' m m' h k = same-says A {S} {S'} (pointwise-ω λ Ψ → pointwiseω λ σ → pointwise λ t → h Ψ σ t) m m' h k
