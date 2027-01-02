import Cubes.Decisions

module Moving.Numbers (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open import Cubes.KanTypes Variables using (raw)
open import Cubes.Base Variables using (retype; tm-equal; _[_]ᶜ)
open import Cubes.Numbers Variables using (ℕᶜ; ze-term; su-term; recᶜ; recᶜ-ze; recᶜ-su)
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
import Model.Numbers
open import Valued.Contexts Variables using (pᵛ; both)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Numbers Variables using (ℕᵛ)
open import Valued.NumberType Variables decisions using (ℕᴷ; ℕᴷ-[]; ℕᴷ-type)
open Model.Numbers sorts substitutions contexts

opaque
  unfolding type-of pᵛ ℕᵛ

  whole-ℕ : (Γᴹ : Conᴹ Γ) → Whole-kan (with-con Γᴹ) zero
  whole-ℕ Γᴹ = ℕᴷ {Γᵛ = with-con Γᴹ}

  whole-ℕ-says : (Γᴹ : Conᴹ Γ) → plain (whole-ℕ Γᴹ) ≡ω both ℕ ℕᶜ
  whole-ℕ-says Γᴹ = ℕᴷ-type {Γᵛ = with-con Γᴹ}

  whole-ℕ-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → whole-ℕ Γᴹ [ σᴹ ]ʷ ≡ω whole-ℕ Δᴹ
  whole-ℕ-[] σᴹ = ℕᴷ-[] (with-sub σᴹ)

ℕ-with : {Γᴹ : Conᴹ Γ} → Tyᴹ Γᴹ zero ℕ
ℕ-with {Γᴹ = Γᴹ} = said-as ℕᶜ (whole-ℕ Γᴹ) (whole-ℕ-says Γᴹ)

numbers : Numbers
numbers = record
  { ℕᴹ = ℕ-with
  ; zeᴹ = λ e → retype {Aᴹ = ℕᶜ} (raw-is e) ze-term
  ; suᴹ = λ nᴹ e → retype {Aᴹ = ℕᶜ} (raw-is e) (su-term nᴹ)
  ; ℕ[]ᴹ = λ {σᴹ = σᴹ} → said-moved _ (whole-ℕ _) (whole-ℕ-says _) σᴹ _ (whole-ℕ-says _) (whole-ℕ-[] σᴹ)
  ; ze[]ᴹ = λ { refl refl e'' → refl }
  ; su[]ᴹ = λ { refl refl f e'' → refl }
  ; recᴹ = λ Pᴷ h a b c zᴹ sᴹ nᴹ d → retype {Aᴹ = raw (Pᴷ [ one nᴹ h ]Tᴹ)} (raw-is d) (recᶜ Pᴷ zᴹ sᴹ nᴹ)
  ; reczeᴹ = λ { {Pᴹ = Pᴷ} h a b c {zᴹ} {sᴹ} e refl d' → tm-equal _ _ λ Ψ γ x → recᶜ-ze Pᴷ zᴹ sᴹ Ψ γ x }
  ; recsuᴹ = λ { {Pᴹ = Pᴷ} h a b c {zᴹ} {sᴹ} {nᴹ} e refl d' → tm-equal _ _ λ Ψ γ x → recᶜ-su Pᴷ zᴹ sᴹ nᴹ Ψ γ x }
  ; rec[]ᴹ = λ { h a b c refl refl a' k m h' b' c' v l w d' → refl }
  }
