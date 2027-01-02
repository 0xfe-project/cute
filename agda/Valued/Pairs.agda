module Valued.Pairs (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Pairs
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Pairs Variables hiding (both)
open import Valued.Contexts Variables
open import Valued.Moves Variables using (whole-tm)

opaque
  unfolding pᵛ

  Σᵛ : (A : Tyᵛ Γᵛ i) → Tyᵛ (Γᵛ ▷ᵛ A) i → Tyᵛ Γᵛ i
  Σᵛ A B = both (Σ (Whole-ty.syn A) (Whole-ty.syn B)) (Σᶜ (Whole-ty.val A) (Whole-ty.val B))

  syn-Σ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} → ⌊ Σᵛ A B ⌋ᵀ ≡ Σ ⌊ A ⌋ᵀ ⌊ B ⌋ᵀ
  syn-Σ = refl
  Σ[]ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {σ : Subᵛ Δᵛ Γᵛ} → Σᵛ A B [ σ ]ᵛᵀ ≡ω Σᵛ (A [ σ ]ᵛᵀ) (B [ σ ↑ᵛ ]ᵛᵀ)
  Σ[]ᵛ = refl
{-# REWRITE syn-Σ Σ[]ᵛ #-}

opaque
  unfolding Σᵛ

  pairᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C : Tyᵛ Γᵛ i} (t : Tmᵛ Γᵛ A) → Tmᵛ Γᵛ (B [ ⟨ t ⟩ᵛ ]ᵛᵀ) → C ≡ω Σᵛ A B → Tmᵛ Γᵛ C
  pairᵛ {A = A} {B} {C} t u e = both (pair {A = Whole-ty.syn A} {Whole-ty.syn B} (Whole-tm.syn t) (Whole-tm.syn u) (same-types e))
    (retype {Aᴹ = Σᶜ (Whole-ty.val A) (Whole-ty.val B)} {Whole-ty.val C} (is-type e) (pairedᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} (Whole-tm.val t) (Whole-tm.val u)))

  part₁ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω Σᵛ A B → D ≡ω A → Tmᵛ Γᵛ D
  part₁ᵛ {A = A} {B} {C} {D} t e d = both (part₁ {A = Whole-ty.syn A} {Whole-ty.syn B} (Whole-tm.syn t) (same-types e) (same-types d))
    (retype {Aᴹ = Whole-ty.val A} {Whole-ty.val D} (is-type d) (part₁ᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} {Cᴹ = Whole-ty.val C} (Whole-tm.val t) (is-type e)))

  syn-pair : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {u : Tmᵛ Γᵛ (B [ ⟨ t ⟩ᵛ ]ᵛᵀ)} {e : C ≡ω Σᵛ A B} →
    ⌊ pairᵛ {A = A} {B} t u e ⌋ᵗ ≡ pair {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ t ⌋ᵗ ⌊ u ⌋ᵗ (same-types e)
  syn-pair = refl
  syn-part₁ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Σᵛ A B} {d : D ≡ω A} →
    ⌊ part₁ᵛ {A = A} {B} t e d ⌋ᵗ ≡ part₁ {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e) (same-types d)
  syn-part₁ = refl
  pair[]ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {u : Tmᵛ Γᵛ (B [ ⟨ t ⟩ᵛ ]ᵛᵀ)} {e : C ≡ω Σᵛ A B} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i}
    {e' : X ≡ω C [ σ ]ᵛᵀ} → pairᵛ {A = A} {B} t u e [ σ ]ᵛ e' ≡ω pairᵛ {A = A [ σ ]ᵛᵀ} {B [ σ ↑ᵛ ]ᵛᵀ} (t [ σ ]ᵛ refl) (u [ σ ]ᵛ refl) (type-at σ e' e)
  pair[]ᵛ {e = refl} {e' = refl} = refl
  part₁[]ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Σᵛ A B} {d : D ≡ω A} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i}
    {e' : X ≡ω D [ σ ]ᵛᵀ} → part₁ᵛ {A = A} {B} t e d [ σ ]ᵛ e' ≡ω part₁ᵛ {A = A [ σ ]ᵛᵀ} {B [ σ ↑ᵛ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ refl e) (type-at σ e' d)
  part₁[]ᵛ {e = refl} {d = refl} {e' = refl} = refl
  part₁-pairᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {u : Tmᵛ Γᵛ (B [ ⟨ t ⟩ᵛ ]ᵛᵀ)} {e e' : C ≡ω Σᵛ A B} {d : D ≡ω A} →
    part₁ᵛ {A = A} {B} (pairᵛ {A = A} {B} t u e) e' d ≡ω t [ idᵛ ]ᵛ d
  part₁-pairᵛ {e = refl} {d = refl} = refl
{-# REWRITE syn-pair syn-part₁ pair[]ᵛ part₁[]ᵛ part₁-pairᵛ #-}

opaque
  unfolding pairᵛ

  part₂ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} (t : Tmᵛ Γᵛ C) (e : C ≡ω Σᵛ A B) → D ≡ω B [ ⟨ part₁ᵛ {A = A} {B} t e refl ⟩ᵛ ]ᵛᵀ → Tmᵛ Γᵛ D
  part₂ᵛ {A = A} {B} {C} {D} t e d = both (part₂ {A = Whole-ty.syn A} {Whole-ty.syn B} (Whole-tm.syn t) (same-types e) (same-types d))
    (retype {Aᴹ = Whole-ty.val B [ one (part₁ᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} {Cᴹ = Whole-ty.val C} (Whole-tm.val t) (is-type e)) refl ]ᶜ} {Whole-ty.val D} (is-type d)
      (part₂ᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} {Cᴹ = Whole-ty.val C} (Whole-tm.val t) (is-type e)))

  syn-part₂ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Σᵛ A B} {d : D ≡ω B [ ⟨ part₁ᵛ {A = A} {B} t e refl ⟩ᵛ ]ᵛᵀ} →
    ⌊ part₂ᵛ {A = A} {B} t e d ⌋ᵗ ≡ part₂ {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e) (same-types d)
  syn-part₂ = refl
  part₂[]ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Σᵛ A B} {d : D ≡ω B [ ⟨ part₁ᵛ {A = A} {B} t e refl ⟩ᵛ ]ᵛᵀ} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i}
    {e' : X ≡ω D [ σ ]ᵛᵀ} → part₂ᵛ {A = A} {B} t e d [ σ ]ᵛ e' ≡ω part₂ᵛ {A = A [ σ ]ᵛᵀ} {B [ σ ↑ᵛ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ refl e) (type-at σ e' d)
  part₂[]ᵛ {e = refl} {d = refl} {e' = refl} = refl
  part₂-pairᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {u : Tmᵛ Γᵛ (B [ ⟨ t ⟩ᵛ ]ᵛᵀ)} {e e' : C ≡ω Σᵛ A B} {d : D ≡ω B [ ⟨ t ⟩ᵛ ]ᵛᵀ} →
    part₂ᵛ {A = A} {B} (pairᵛ {A = A} {B} t u e) e' d ≡ω u [ idᵛ ]ᵛ d
  part₂-pairᵛ {e = refl} {d = refl} = refl
{-# REWRITE syn-part₂ part₂[]ᵛ part₂-pairᵛ #-}

opaque
  unfolding part₂ᵛ

  pair-partsᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} (t : Tmᵛ Γᵛ (Σᵛ A B)) → pairᵛ {A = A} {B} (part₁ᵛ {A = A} {B} t refl refl) (part₂ᵛ {A = A} {B} t refl refl) refl ≡ω t
  pair-partsᵛ {A = A} {B} t = whole-tm (parts-again {Aᴹ = Whole-ty.val A} {Whole-ty.val B} (Whole-tm.val t))

same-pairᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {t t' : Tmᵛ Γᵛ A} {u : Tmᵛ Γᵛ (B [ ⟨ t ⟩ᵛ ]ᵛᵀ)} {u' : Tmᵛ Γᵛ (B [ ⟨ t' ⟩ᵛ ]ᵛᵀ)} → t ≡ω t' → (e : B [ ⟨ t ⟩ᵛ ]ᵛᵀ ≡ω B [ ⟨ t' ⟩ᵛ ]ᵛᵀ) → u ≡ω u' [ idᵛ ]ᵛ e →
  pairᵛ {A = A} {B} t u refl ≡ω pairᵛ {A = A} {B} t' u' refl
same-pairᵛ refl e refl = refl
