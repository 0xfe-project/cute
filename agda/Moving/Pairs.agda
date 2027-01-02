import Cubes.Decisions

module Moving.Pairs (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Pairs
open import Cubes.KanTypes Variables using (raw)
open import Cubes.Pairs Variables using (Σᶜ)
import Cubes.Pairs
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
import Model.Pairs
open import Valued.Contexts Variables using (pᵛ; both)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Pairs Variables using (Σᵛ)
open import Valued.Families Variables using (familyᵛ)
open import Valued.PairType Variables decisions using (Σᴷ; Σᴷ-[]; Σᴷ-type)
open Model.Pairs sorts substitutions contexts

private
  module O = Model.Pairs.Pairs (Cubes.Pairs.pairs Variables)

opaque
  unfolding type-of pᵛ Σᵛ

  whole-Σ : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) → Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B → Whole-kan (with-con Γᴹ) i
  whole-Σ {Γᴹ = Γᴹ} Aᴷ Bᴷ = Σᴷ {Γᵛ = with-con Γᴹ} (familyᵛ (with-kan Aᴷ) (with-kan Bᴷ))

  whole-Σ-says : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) → plain (whole-Σ Aᴷ Bᴷ) ≡ω both (Σ A B) (Σᶜ (raw Aᴷ) (raw Bᴷ))
  whole-Σ-says {Γᴹ = Γᴹ} Aᴷ Bᴷ = Σᴷ-type {Γᵛ = with-con Γᴹ} {F = familyᵛ (with-kan Aᴷ) (with-kan Bᴷ)}

  whole-Σ-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) →
    whole-Σ Aᴷ Bᴷ [ σᴹ ]ʷ ≡ω whole-Σ (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ up Aᴷ σᴹ refl ]Tᴹ)
  whole-Σ-[] Aᴷ Bᴷ σᴹ = Σᴷ-[] (familyᵛ (with-kan Aᴷ) (with-kan Bᴷ)) (with-sub σᴹ)

Σ-with : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) → Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B → Tyᴹ Γᴹ i (Σ A B)
Σ-with Aᴷ Bᴷ = said-as (Σᶜ (raw Aᴷ) (raw Bᴷ)) (whole-Σ Aᴷ Bᴷ) (whole-Σ-says Aᴷ Bᴷ)

pairs : Pairs
pairs = record
  { Σᴹ = Σ-with
  ; pairᴹ = λ {Aᴹ = Aᴷ} {Bᴹ = Bᴷ} tᴹ a uᴹ e → O.pairᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ (raw-is a) uᴹ (raw-is e)
  ; part₁ᴹ = λ {Aᴹ = Aᴷ} {Bᴹ = Bᴷ} tᴹ e d → O.part₁ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ (raw-is e) (raw-is d)
  ; part₂ᴹ = λ {Aᴹ = Aᴷ} {Bᴹ = Bᴷ} tᴹ e a d → O.part₂ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ (raw-is e) (raw-is a) (raw-is d)
  ; Σ[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {σᴹ} l → said-moved _ (whole-Σ Aᴷ Bᴷ) (whole-Σ-says Aᴷ Bᴷ) σᴹ _ (whole-Σ-says (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ up Aᴷ σᴹ refl ]Tᴹ)) (whole-Σ-[] Aᴷ Bᴷ σᴹ)
  ; pair[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {tᴹ} {Cᴷ} {Xᴷ} {σᴹ} l a {uᴹ} e e' b g e'' →
      O.pair[]ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {tᴹ} {raw Cᴷ} {raw Xᴷ} {σᴹ} (raw-is l) (raw-is a) {uᴹ} (raw-is e) (raw-is e') (raw-is b) (raw-is g) (raw-is e'')
  ; part₁[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Cᴷ} {tᴹ} {Dᴷ} {Xᴷ} {σᴹ} l e d e' f d' →
      O.part₁[]ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Cᴷ} {tᴹ} {raw Dᴷ} {raw Xᴷ} {σᴹ} (raw-is l) (raw-is e) (raw-is d) (raw-is e') (raw-is f) (raw-is d')
  ; part₂[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Cᴷ} {tᴹ} {Dᴷ} {Xᴷ} {σᴹ} l e a d e' f b d' →
      O.part₂[]ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Cᴷ} {tᴹ} {raw Dᴷ} {raw Xᴷ} {σᴹ} (raw-is l) (raw-is e) (raw-is a) (raw-is d) (raw-is e') (raw-is f) (raw-is b) (raw-is d')
  ; part₁-pairᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Cᴷ} {Dᴷ} {tᴹ} a {uᴹ} e e' d d' → O.part₁-pairᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Cᴷ} {raw Dᴷ} {tᴹ} (raw-is a) {uᴹ} (raw-is e) (raw-is e') (raw-is d) (raw-is d')
  ; part₂-pairᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Cᴷ} {Dᴷ} {tᴹ} a a' {uᴹ} e e' d d' →
      O.part₂-pairᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Cᴷ} {raw Dᴷ} {tᴹ} (raw-is a) (raw-is a') {uᴹ} (raw-is e) (raw-is e') (raw-is d) (raw-is d')
  ; pair-partsᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {tᴹ} a → O.pair-partsᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {tᴹ} (raw-is a)
  }
