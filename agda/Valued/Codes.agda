module Valued.Codes (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Universes
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.KanTypes Variables
open import Cubes.KanUniverse Variables
open import Valued.Contexts Variables
open import Valued.Moves Variables

-- The universe. The value of a type there says what holds for its elements, and how they are carried and composed.
opaque
  unfolding type-of _[_]ᵛ_

  Uᵛ : (i : Nat) → Tyᵛ Γᵛ (suc i)
  Uᵛ i = both (U i) (Uʳ i)

  codeᵛ : Kan Γᵛ i → Tmᵛ Γᵛ (Uᵛ i)
  codeᵛ A = both (code (Whole-kan.syn A) refl) (codeʷ (Whole-kan.val A))

  Elᵛ : Tmᵛ Γᵛ (Uᵛ i) → Kan Γᵛ i
  Elᵛ a = both (El (Whole-tm.syn a)) (Elʷ (Whole-tm.val a))

  syn-U : ⌊ Uᵛ {Γᵛ} i ⌋ᵀ ≡ U i
  syn-U = refl
  U[]ᵛ : {σ : Subᵛ Δᵛ Γᵛ} → Uᵛ i [ σ ]ᵛᵀ ≡ω Uᵛ i
  U[]ᵛ = refl
{-# REWRITE syn-U U[]ᵛ #-}

opaque
  unfolding Uᵛ

  syn-code : {A : Kan Γᵛ i} → ⌊ codeᵛ A ⌋ᵗ ≡ code ⌊ type-of A ⌋ᵀ refl
  syn-code = refl
  syn-El : {a : Tmᵛ Γᵛ (Uᵛ i)} → ⌊ type-of (Elᵛ a) ⌋ᵀ ≡ El ⌊ a ⌋ᵗ
  syn-El = refl
  El[]ᵛ : {a : Tmᵛ Γᵛ (Uᵛ i)} {σ : Subᵛ Δᵛ Γᵛ} → Elᵛ a [ σ ]ᴷᵛ ≡ω Elᵛ (a [ σ ]ᵛ refl)
  El[]ᵛ = refl
  code[]ᵛ : {A : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → codeᵛ A [ σ ]ᵛ refl ≡ω codeᵛ (A [ σ ]ᴷᵛ)
  code[]ᵛ = refl

  El-codeᵛ : {A : Kan Γᵛ i} → Elᵛ (codeᵛ A) ≡ω A
  El-codeᵛ {A = A} = together (El-code (Whole-kan.val A))
    where
    together : ∀ {Γ : Whole-con} {i} {A : Ty (Whole-con.syn Γ) i} {P Q : Tyᴷ (Whole-con.val Γ) i A} → P ≡ω Q → _≡ω_ {A = Whole-kan Γ i} (both A P) (both A Q)
    together refl = refl
  code-Elᵛ : {a : Tmᵛ Γᵛ (Uᵛ i)} → codeᵛ (Elᵛ a) ≡ω a
  code-Elᵛ {a = a} = together (code-El (Whole-tm.val a))
    where
    together : ∀ {Γ : Whole-con} {i} {A : Whole-ty Γ i} {t : Tm (Whole-con.syn Γ) (Whole-ty.syn A)} {P Q : Tmᴹ (Whole-con.val Γ) (Whole-ty.val A) t} → P ≡ω Q → _≡ω_ {A = Whole-tm Γ A} (both t P) (both t Q)
    together refl = refl
{-# REWRITE syn-code syn-El El[]ᵛ code[]ᵛ El-codeᵛ code-Elᵛ #-}
