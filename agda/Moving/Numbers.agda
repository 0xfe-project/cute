open import Cubes.Decisions

module Moving.Numbers (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open import Cubes.KanTypes using (raw)
open import Cubes.Numbers using (ℕᶜ)
import Cubes.Numbers
import Cubes.Contexts
open import Moving.Base
open import Moving.Whole
open import Moving.Said
import Model.Numbers
open import Valued.Contexts using (pᵛ; both)
open import Valued.Moves using (Whole-kan; type-of)
open import Valued.Numbers using (ℕᵛ)
open import Valued.NumberType decisions using (ℕᴷ; ℕᴷ-[]; ℕᴷ-type)
open Model.Numbers sorts substitutions contexts

private
  module O = Model.Numbers.Numbers Cubes.Numbers.numbers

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
  ; zeᴹ = λ {Xᴹ = Xᴷ} e → O.zeᴹ {Xᴹ = raw Xᴷ} (raw-is e)
  ; suᴹ = λ {Xᴹ = Xᴷ} nᴹ e → O.suᴹ {Xᴹ = raw Xᴷ} nᴹ (raw-is e)
  ; ℕ[]ᴹ = λ {σᴹ = σᴹ} → said-moved _ (whole-ℕ _) (whole-ℕ-says _) σᴹ _ (whole-ℕ-says _) (whole-ℕ-[] σᴹ)
  ; ze[]ᴹ = λ {Xᴹ = Xᴷ} {Yᴷ} {σᴹ} e e' e'' → O.ze[]ᴹ {Xᴹ = raw Xᴷ} {raw Yᴷ} {σᴹ} (raw-is e) (raw-is e') (raw-is e'')
  ; su[]ᴹ = λ {nᴹ = nᴹ} {Xᴷ} {Yᴷ} {σᴹ} e e' f e'' → O.su[]ᴹ {nᴹ = nᴹ} {raw Xᴷ} {raw Yᴷ} {σᴹ} (raw-is e) (raw-is e') (raw-is f) (raw-is e'')
  ; recᴹ = λ {Dᴹ = Dᴷ} Pᴷ h a b c zᴹ sᴹ nᴹ d → O.recᴹ {Dᴹ = raw Dᴷ} (raw Pᴷ) (raw-is h) (raw-is a) (raw-is b) (raw-is c) zᴹ sᴹ nᴹ (raw-is d)
  ; reczeᴹ = λ {Pᴹ = Pᴷ} {Dᴷ} h a b c {zᴹ} {tᴹ} e d d' → O.reczeᴹ {Pᴹ = raw Pᴷ} {raw Dᴷ} (raw-is h) (raw-is a) (raw-is b) (raw-is c) {zᴹ} {tᴹ} (raw-is e) (raw-is d) (raw-is d')
  ; recsuᴹ = λ {Pᴹ = Pᴷ} {Dᴷ} h a b c {zᴹ} {tᴹ} {nᴹ} e d d' → O.recsuᴹ {Pᴹ = raw Pᴷ} {raw Dᴷ} (raw-is h) (raw-is a) (raw-is b) (raw-is c) {zᴹ} {tᴹ} {nᴹ} (raw-is e) (raw-is d) (raw-is d')
  ; rec[]ᴹ = λ { h a b c refl refl a' k m h' b' c' v l w d' → refl }
  }
