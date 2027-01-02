module Valued.Terms (Variables : Prop) where

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables hiding (says)
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.KanArrows Variables using (yo; yo-self; to-yo)
open import Valued.Contexts Variables
open import Valued.Moves Variables using (whole-tm)
open import Model.Sorts using (Σω; _,_)
open import Valued.Cubes Variables
open import Valued.Operations Variables using (along)

same-with-values : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {t u : Tm Γ A} (tᴹ : Tmᴹ Γᴹ Aᴹ t) (uᴹ : Tmᴹ Γᴹ Aᴹ u) (e : t ≡ u) →
  (∀ Ψ γ (x : Elem Γᴹ Ψ γ) → carry₀ (λ v _ → of Aᴹ Ψ γ x (v [ γ ] refl)) (value tᴹ Ψ γ x) e ≡ value uᴹ Ψ γ x) → _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)} (t , tᴹ) (u , uᴹ)
same-with-values {A = A} {Aᴹ} {t} tᴹ uᴹ refl h = on-second (tm-equal tᴹ uᴹ h)
  where
  on-second : {v w : Tmᴹ _ Aᴹ t} → v ≡ω w → _≡ω_ {A = Σω (Tm _ A) (Tmᴹ _ Aᴹ)} (t , v) (t , w)
  on-second refl = refl

module _ {Γ : Conᵛ} {i : Nat} (A : Tyᵛ Γ i) (t : Tm ⌊ Γ ⌋ ⌊ A ⌋ᵀ) where
  -- A term with a value over every cube in its context
  Values : Setω
  Values = ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) → Holdsᵛ (A [ σ ]ᵛᵀ) (t [ ⌊ σ ⌋ˢ ] refl)

  Values-shift : Values → Propω
  Values-shift v = ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) Φ (δ : Φ ⇒ Ψ) → shiftᵛ (A [ σ ]ᵛᵀ) (t [ ⌊ σ ⌋ˢ ] refl) (v Ψ σ) δ ≡ v Φ (σ ∘ᵛ onᵛ δ)

opaque
  unfolding shiftᵛ

  valued : (A : Tyᵛ Γᵛ i) (t : Tm ⌊ Γᵛ ⌋ ⌊ A ⌋ᵀ) (v : Values A t) → Values-shift A t v → Tmᵛ Γᵛ A
  valued A t v s = both t (tm (λ Ψ γ x → v Ψ (both γ (to-yo x))) (λ Ψ γ x Φ ρ → s Ψ (both γ (to-yo x)) Φ ρ))

  syn-valued : {A : Tyᵛ Γᵛ i} {t : Tm ⌊ Γᵛ ⌋ ⌊ A ⌋ᵀ} {v : Values A t} {s : Values-shift A t v} → ⌊ valued A t v s ⌋ᵗ ≡ t
  syn-valued = refl
{-# REWRITE syn-valued #-}

opaque
  unfolding valued

  at-valued : (A : Tyᵛ Γᵛ i) (t : Tm ⌊ Γᵛ ⌋ ⌊ A ⌋ᵀ) (v : Values A t) (s : Values-shift A t v) (σ : Subᵛ (yoᵛ Ψ) Γᵛ) → atᵛ (A [ σ ]ᵛᵀ) (valued A t v s [ σ ]ᵛ refl) ≡ v Ψ σ
  at-valued A t v s σ = refl

  -- Terms are equal if they are equal as terms of the language and have the same values.
  terms-equal : {A : Tyᵛ Γᵛ i} (t u : Tmᵛ Γᵛ A) (e : ⌊ t ⌋ᵗ ≡ ⌊ u ⌋ᵗ) →
    (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γᵛ) → carry₀ (λ x _ → Holdsᵛ (A [ σ ]ᵛᵀ) (x [ ⌊ σ ⌋ˢ ] refl)) (atᵛ (A [ σ ]ᵛᵀ) (t [ σ ]ᵛ refl)) e ≡ atᵛ (A [ σ ]ᵛᵀ) (u [ σ ]ᵛ refl)) → t ≡ω u
  terms-equal {A = A} t u e h = whole-tm (same-with-values {Aᴹ = Whole-ty.val A} _ _ e λ Ψ γ x → h Ψ (both γ (to-yo x)))

-- A term over a cube is given by the term of the language and its value there.
opaque
  unfolding shiftᵛ

  tm-at : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ) A) → tmᵛ A ⌊ t ⌋ᵗ (atᵛ A t) ≡ω t
  tm-at {Ψ = Ψ} A t = whole-tm (same-with-values {Aᴹ = Whole-ty.val A} _ _ refl λ Φ ρ _ → value-shift (Whole-tm.val t) Ψ id (yo-self id) Φ ρ)

-- The same for a term that is equal to one with a value
tm-along : (A : Tyᵛ (yoᵛ Ψ) i) (s : Tmᵛ (yoᵛ Ψ) A) {u : Tm (cube Ψ) ⌊ A ⌋ᵀ} (e : ⌊ s ⌋ᵗ ≡ u) → tmᵛ A u (along A s e) ≡ω s
tm-along A s refl = tm-at A s

opaque
  unfolding valued

  -- Replacing in a term that is given by values
  valued-moved : (A : Tyᵛ Γᵛ i) (t : Tm ⌊ Γᵛ ⌋ ⌊ A ⌋ᵀ) (v : Values A t) (s : Values-shift A t v) (σ : Subᵛ Δᵛ Γᵛ) (v' : Values (A [ σ ]ᵛᵀ) (t [ ⌊ σ ⌋ˢ ] refl)) (s' : Values-shift (A [ σ ]ᵛᵀ) (t [ ⌊ σ ⌋ˢ ] refl) v') →
    (∀ Ψ (δ : Subᵛ (yoᵛ Ψ) Δᵛ) → v Ψ (σ ∘ᵛ δ) ≡ v' Ψ δ) → valued A t v s [ σ ]ᵛ refl ≡ω valued (A [ σ ]ᵛᵀ) (t [ ⌊ σ ⌋ˢ ] refl) v' s'
  valued-moved A t v s σ v' s' h = whole-tm (same-with-values {Aᴹ = Whole-ty.val (A [ σ ]ᵛᵀ)} _ _ refl λ Ψ γ x → h Ψ (both γ (to-yo x)))

-- Terms are equal if they are equal as terms of the language and over every cube.
equal-over-cubes : {A : Tyᵛ Γᵛ i} (t u : Tmᵛ Γᵛ A) → ⌊ t ⌋ᵗ ≡ ⌊ u ⌋ᵗ → (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γᵛ) → t [ σ ]ᵛ refl ≡ω u [ σ ]ᵛ refl) → t ≡ω u
equal-over-cubes {A = A} t u e h = terms-equal t u e λ Ψ σ →
  trans (carried-through (_[ ⌊ σ ⌋ˢ ] refl) (Holdsᵛ (A [ σ ]ᵛᵀ)) (atᵛ (A [ σ ]ᵛᵀ) (t [ σ ]ᵛ refl)) e) (same-value (A [ σ ]ᵛᵀ) (h Ψ σ) (cong (_[ ⌊ σ ⌋ˢ ] refl) e))
  where
  carried-through : ∀ {ℓ m n} {X : Set ℓ} {Y : Set m} (f : X → Y) (P : Y → Set n) {x y : X} (v : P (f x)) (e : x ≡ y) → carry₀ (λ z _ → P (f z)) v e ≡ carry₀ (λ z _ → P z) v (cong f e)
  carried-through f P v refl = refl
  same-value : ∀ {Ψ} (B : Tyᵛ (yoᵛ Ψ) _) {x y : Tmᵛ (yoᵛ Ψ) B} → x ≡ω y → (e : ⌊ x ⌋ᵗ ≡ ⌊ y ⌋ᵗ) → carry₀ (λ v _ → Holdsᵛ B v) (atᵛ B x) e ≡ atᵛ B y
  same-value B refl e = refl

-- A term of a type described in one way, seen in an equal type
seen-in : {A B : Tyᵛ (yoᵛ Ψ) i} (E : A ≡ω B) {t : Tm (cube Ψ) ⌊ A ⌋ᵀ} (v : Holdsᵛ A t) (H : Holdsᵛ A t ≡ Holdsᵛ B (t [ id ] sym (same-types E))) →
  tmᵛ A t v [ idᵛ ]ᵛ symω E ≡ω tmᵛ B (t [ id ] sym (same-types E)) (carry₀ (λ X _ → X) v H)
seen-in refl v H = refl
