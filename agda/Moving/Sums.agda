import Cubes.Decisions

module Moving.Sums (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open import Cubes.KanTypes Variables using (raw)
open import Cubes.Base Variables using (retype; tm-equal; values; go; _[_]ᶜ)
open import Cubes.Sums Variables using (Sumᶜ; inlᶜ; inrᶜ; casesᶜ; casesᶜ-inl; casesᶜ-inr; by-element-moved)
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
import Model.Sums
open import Valued.Contexts Variables using (pᵛ; both)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Sums Variables using (Sumᵛ)
open import Valued.SumType Variables decisions using (Sumᴷ; Sumᴷ-[]; Sumᴷ-type)
open Model.Sums sorts substitutions contexts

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
  ; inlᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} tᴹ e → retype {Aᴹ = Sumᶜ (raw Aᴷ) (raw Bᴷ)} (raw-is e) (inlᶜ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ)
  ; inrᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} tᴹ e → retype {Aᴹ = Sumᶜ (raw Aᴷ) (raw Bᴷ)} (raw-is e) (inrᶜ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ)
  ; Sum[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {σᴹ} → said-moved _ (whole-Sum Aᴷ Bᴷ) (whole-Sum-says Aᴷ Bᴷ) σᴹ _ (whole-Sum-says (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ)) (whole-Sum-[] Aᴷ Bᴷ σᴹ)
  ; inl[]ᴹ = λ { refl refl e'' → refl }
  ; inr[]ᴹ = λ { refl refl e'' → refl }
  ; casesᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} Pᴷ v w lᴹ rᴹ uᴹ h d → retype {Aᴹ = raw (Pᴷ [ one uᴹ h ]Tᴹ)} (raw-is d) (casesᶜ (raw Aᴷ) (raw Bᴷ) Pᴷ lᴹ rᴹ uᴹ)
  ; cases[]ᴹ = λ { {Aᴹ = Aᴷ} {Bᴷ} {σᴹ = σᴹ} {Pᴷ} v w {lᴹ} {rᴹ} {uᴹ} h refl refl f v' w' a b m n k h' d' → tm-equal _ _ λ Ψ γ x → by-element-moved (raw Aᴷ) (raw Bᴷ) Pᴷ lᴹ rᴹ σᴹ x (values uᴹ (go σᴹ x)) }
  ; cases-inlᴹ = λ { {Aᴹ = Aᴷ} {Bᴷ} {Pᴹ = Pᴷ} v w {lᴹ} {rᴹ} {tᴹ} e h refl a d' → tm-equal _ _ λ Ψ γ x → casesᶜ-inl (raw Aᴷ) (raw Bᴷ) Pᴷ lᴹ rᴹ tᴹ Ψ γ x }
  ; cases-inrᴹ = λ { {Aᴹ = Aᴷ} {Bᴷ} {Pᴹ = Pᴷ} v w {lᴹ} {rᴹ} {tᴹ} e h refl a d' → tm-equal _ _ λ Ψ γ x → casesᶜ-inr (raw Aᴷ) (raw Bᴷ) Pᴷ lᴹ rᴹ tᴹ Ψ γ x }
  }
