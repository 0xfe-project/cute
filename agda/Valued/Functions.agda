module Valued.Functions (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Functions
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Functions Variables
open import Model.Functions sorts substitutions contexts using (Functions)
open Functions functions using (Πηᴹ)
open import Model.Sorts using (Σω; _,_)
open import Valued.Contexts Variables

opaque
  unfolding pᵛ

  Πᵛ : (A : Tyᵛ Γᵛ i) → Tyᵛ (Γᵛ ▷ᵛ A) i → Tyᵛ Γᵛ i
  Πᵛ A B = both (Π (Whole-ty.syn A) (Whole-ty.syn B)) (Πᶜ (Whole-ty.val A) (Whole-ty.val B))

  syn-Π : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} → ⌊ Πᵛ A B ⌋ᵀ ≡ Π ⌊ A ⌋ᵀ ⌊ B ⌋ᵀ
  syn-Π = refl
  Π[]ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {σ : Subᵛ Δᵛ Γᵛ} → Πᵛ A B [ σ ]ᵛᵀ ≡ω Πᵛ (A [ σ ]ᵛᵀ) (B [ σ ↑ᵛ ]ᵛᵀ)
  Π[]ᵛ = refl
{-# REWRITE syn-Π Π[]ᵛ #-}

opaque
  unfolding Πᵛ

  lamᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C : Tyᵛ Γᵛ i} → Tmᵛ (Γᵛ ▷ᵛ A) B → C ≡ω Πᵛ A B → Tmᵛ Γᵛ C
  lamᵛ {A = A} {B} {C} t e = both (lam (Whole-tm.syn t) (same-types e)) (retype {Aᴹ = Πᶜ (Whole-ty.val A) (Whole-ty.val B)} {Whole-ty.val C} (is-type e) (lamᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} (Whole-tm.val t)))

  appᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ C → C ≡ω Πᵛ A B → (u : Tmᵛ Γᵛ A) → D ≡ω B [ ⟨ u ⟩ᵛ ]ᵛᵀ → Tmᵛ Γᵛ D
  appᵛ {A = A} {B} {C} {D} t e u d = both (app (Whole-tm.syn t) (same-types e) (Whole-tm.syn u) (same-types d))
    (applied {Aᴹ = Whole-ty.val A} {Whole-ty.val B} {Cᴹ = Whole-ty.val C} {Whole-ty.val D} (Whole-tm.val t) (is-type e) (Whole-tm.val u) (is-type d))

  syn-lam : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C : Tyᵛ Γᵛ i} {t : Tmᵛ (Γᵛ ▷ᵛ A) B} {e : C ≡ω Πᵛ A B} → ⌊ lamᵛ t e ⌋ᵗ ≡ lam {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e)
  syn-lam = refl
  syn-app : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Πᵛ A B} {u : Tmᵛ Γᵛ A} {d : D ≡ω B [ ⟨ u ⟩ᵛ ]ᵛᵀ} →
    ⌊ appᵛ {A = A} {B} t e u d ⌋ᵗ ≡ app {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e) ⌊ u ⌋ᵗ (same-types d)
  syn-app = refl
  lam[]ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C : Tyᵛ Γᵛ i} {t : Tmᵛ (Γᵛ ▷ᵛ A) B} {e : C ≡ω Πᵛ A B} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i}
    {e' : X ≡ω C [ σ ]ᵛᵀ} → lamᵛ {A = A} {B} t e [ σ ]ᵛ e' ≡ω lamᵛ (t [ σ ↑ᵛ ]ᵛ refl) (type-at σ e' e)
  lam[]ᵛ {e = refl} {e' = refl} = refl
  app[]ᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ C} {e : C ≡ω Πᵛ A B} {u : Tmᵛ Γᵛ A} {d : D ≡ω B [ ⟨ u ⟩ᵛ ]ᵛᵀ}
    {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    appᵛ {A = A} {B} t e u d [ σ ]ᵛ e' ≡ω appᵛ {A = A [ σ ]ᵛᵀ} {B [ σ ↑ᵛ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ refl e) (u [ σ ]ᵛ refl) (type-at σ e' d)
  app[]ᵛ {e = refl} {d = refl} {e' = refl} = refl
  Πβᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {C D : Tyᵛ Γᵛ i} {t : Tmᵛ (Γᵛ ▷ᵛ A) B} {e e' : C ≡ω Πᵛ A B} {u : Tmᵛ Γᵛ A} {d : D ≡ω B [ ⟨ u ⟩ᵛ ]ᵛᵀ} →
    appᵛ {A = A} {B} (lamᵛ {A = A} {B} t e) e' u d ≡ω t [ ⟨ u ⟩ᵛ ]ᵛ d
  Πβᵛ {e = refl} {d = refl} = refl
{-# REWRITE syn-lam syn-app lam[]ᵛ app[]ᵛ Πβᵛ #-}

whole-function : ∀ {Γ i} {A : Whole-ty Γ i} {t u : Tm (Whole-con.syn Γ) (Whole-ty.syn A)} {tᴹ : Tmᴹ (Whole-con.val Γ) (Whole-ty.val A) t} {uᴹ : Tmᴹ (Whole-con.val Γ) (Whole-ty.val A) u} →
  _≡ω_ {A = Σω (Tm (Whole-con.syn Γ) (Whole-ty.syn A)) (Tmᴹ (Whole-con.val Γ) (Whole-ty.val A))} (t , tᴹ) (u , uᴹ) → _≡ω_ {A = Whole-tm Γ A} (both t tᴹ) (both u uᴹ)
whole-function refl = refl

opaque
  unfolding lamᵛ

  again : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {t : Tmᵛ Γᵛ (Πᵛ A B)} (d : B ≡ω B [ pᵛ ↑ᵛ ]ᵛᵀ [ ⟨ qᵛ refl ⟩ᵛ ]ᵛᵀ) →
    lamᵛ (appᵛ {A = A [ pᵛ ]ᵛᵀ} {B [ pᵛ ↑ᵛ ]ᵛᵀ} (t [ pᵛ ]ᵛ refl) refl (qᵛ refl) d) refl ≡ω t
  again {A = A} {B} {t} d = whole-function (Πηᴹ {Aᴹ = Whole-ty.val A} {Bᴹ = Whole-ty.val B} {tᴹ = Whole-tm.val t} refl refl refl (is-type d))

Πηᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {t : Tmᵛ Γᵛ (Πᵛ A B)} → lamᵛ (appᵛ {A = A [ pᵛ ]ᵛᵀ} {B [ pᵛ ↑ᵛ ]ᵛᵀ} (t [ pᵛ ]ᵛ refl) refl (qᵛ refl) refl) refl ≡ω t
Πηᵛ {A = A} {B} {t} = again {A = A} {B} {t} refl
