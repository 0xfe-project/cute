open import Cubes.Decisions

module Moving.Sums (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open import Cubes.KanTypes using (raw)
open import Cubes.Sums using (Sumᶜ)
import Cubes.Sums
import Cubes.Contexts
open import Moving.Base
open import Moving.Whole
open import Moving.Said
import Model.Sums
open import Valued.Contexts using (pᵛ; both)
open import Valued.Moves using (Whole-kan; type-of)
open import Valued.Sums using (Sumᵛ)
open import Valued.SumType decisions using (Sumᴷ; Sumᴷ-[]; Sumᴷ-type)
open Model.Sums sorts substitutions contexts

private
  module O = Model.Sums.Sums Cubes.Sums.sums

opaque
  unfolding type-of pᵛ Sumᵛ

  whole-Sum : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i B → Whole-kan (with-con Γᴹ) i
  whole-Sum {Γᴹ = Γᴹ} Aᴷ Bᴷ = Sumᴷ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) (with-kan Bᴷ)

  whole-Sum-says : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) → plain (whole-Sum Aᴷ Bᴷ) ≡ω both (Sum A B) (Sumᶜ (raw Aᴷ) (raw Bᴷ))
  whole-Sum-says {Γᴹ = Γᴹ} Aᴷ Bᴷ = Sumᴷ-type {Γᵛ = with-con Γᴹ} {A = with-kan Aᴷ} {with-kan Bᴷ}

  whole-Sum-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → whole-Sum Aᴷ Bᴷ [ σᴹ ]ʷ ≡ω whole-Sum (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ)
  whole-Sum-[] Aᴷ Bᴷ σᴹ = Sumᴷ-[] (with-kan Aᴷ) (with-kan Bᴷ) (with-sub σᴹ)

Sum-with : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i B → Tyᴹ Γᴹ i (Sum A B)
Sum-with Aᴷ Bᴷ = said-as (Sumᶜ (raw Aᴷ) (raw Bᴷ)) (whole-Sum Aᴷ Bᴷ) (whole-Sum-says Aᴷ Bᴷ)

sums : Sums
sums = record
  { Sumᴹ = Sum-with
  ; inlᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} tᴹ e → O.inlᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ (raw-is e)
  ; inrᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} tᴹ e → O.inrᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ (raw-is e)
  ; Sum[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {σᴹ} → said-moved _ (whole-Sum Aᴷ Bᴷ) (whole-Sum-says Aᴷ Bᴷ) σᴹ _ (whole-Sum-says (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ)) (whole-Sum-[] Aᴷ Bᴷ σᴹ)
  ; inl[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Cᴷ} {tᴹ} {Xᴷ} {σᴹ} e e' e'' → O.inl[]ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Cᴷ} {tᴹ} {raw Xᴷ} {σᴹ} (raw-is e) (raw-is e') (raw-is e'')
  ; inr[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Cᴷ} {tᴹ} {Xᴷ} {σᴹ} e e' e'' → O.inr[]ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Cᴷ} {tᴹ} {raw Xᴷ} {σᴹ} (raw-is e) (raw-is e') (raw-is e'')
  ; casesᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Dᴷ} Pᴷ v w lᴹ rᴹ uᴹ h d → O.casesᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Dᴷ} (raw Pᴷ) (raw-is v) (raw-is w) lᴹ rᴹ uᴹ (raw-is h) (raw-is d)
  ; cases[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Dᴷ} {Xᴷ} {σᴹ = σᴹ} {Pᴷ} v w {lᴹ} {rᴹ} {uᴹ} h d e f v' w' a b m n k h' d' →
      O.cases[]ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Dᴷ} {raw Xᴷ} {σᴹ = σᴹ} {raw Pᴷ} (raw-is v) (raw-is w) {lᴹ} {rᴹ} {uᴹ} (raw-is h) (raw-is d) (raw-is e) (raw-is f) (raw-is v') (raw-is w') (raw-is a) (raw-is b)
        (raw-is m) (raw-is n) (raw-is k) (raw-is h') (raw-is d')
  ; cases-inlᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Dᴷ} {Pᴹ = Pᴷ} v w {lᴹ} {rᴹ} {tᴹ} e h d a d' → O.cases-inlᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Dᴷ} {Pᴹ = raw Pᴷ} (raw-is v) (raw-is w) {lᴹ} {rᴹ} {tᴹ} (raw-is e) (raw-is h) (raw-is d) (raw-is a) (raw-is d')
  ; cases-inrᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Dᴷ} {Pᴹ = Pᴷ} v w {lᴹ} {rᴹ} {tᴹ} e h d a d' → O.cases-inrᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Dᴷ} {Pᴹ = raw Pᴷ} (raw-is v) (raw-is w) {lᴹ} {rᴹ} {tᴹ} (raw-is e) (raw-is h) (raw-is d) (raw-is a) (raw-is d')
  }
