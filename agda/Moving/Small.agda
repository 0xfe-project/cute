open import Cubes.Decisions

module Moving.Small (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Small
open import Cubes.KanTypes using (raw)
open import Cubes.Small using (Emptyᶜ; Unitᶜ)
import Cubes.Small
import Cubes.Contexts
open import Moving.Base
open import Moving.Whole
open import Moving.Said
import Model.Small
open import Valued.Contexts using (pᵛ; both)
open import Valued.Moves using (Whole-kan; type-of)
open import Valued.Small using (Emptyᵛ; Unitᵛ)
open import Valued.SmallTypes decisions using (Emptyᴷ; Emptyᴷ-[]; Emptyᴷ-type; Unitᴷ; Unitᴷ-[]; Unitᴷ-type)
open Model.Small sorts substitutions contexts

private
  module O = Model.Small.Small Cubes.Small.small

opaque
  unfolding type-of pᵛ Emptyᵛ

  whole-Empty : (Γᴹ : Conᴹ Γ) → Whole-kan (with-con Γᴹ) zero
  whole-Empty Γᴹ = Emptyᴷ {Γᵛ = with-con Γᴹ}

  whole-Empty-says : (Γᴹ : Conᴹ Γ) → plain (whole-Empty Γᴹ) ≡ω both Empty Emptyᶜ
  whole-Empty-says Γᴹ = Emptyᴷ-type {Γᵛ = with-con Γᴹ}

  whole-Empty-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → whole-Empty Γᴹ [ σᴹ ]ʷ ≡ω whole-Empty Δᴹ
  whole-Empty-[] σᴹ = Emptyᴷ-[] (with-sub σᴹ)

Empty-with : {Γᴹ : Conᴹ Γ} → Tyᴹ Γᴹ zero Empty
Empty-with {Γᴹ = Γᴹ} = said-as Emptyᶜ (whole-Empty Γᴹ) (whole-Empty-says Γᴹ)

opaque
  unfolding type-of pᵛ Unitᵛ

  whole-Unit : (Γᴹ : Conᴹ Γ) → Whole-kan (with-con Γᴹ) zero
  whole-Unit Γᴹ = Unitᴷ {Γᵛ = with-con Γᴹ}

  whole-Unit-says : (Γᴹ : Conᴹ Γ) → plain (whole-Unit Γᴹ) ≡ω both Unit Unitᶜ
  whole-Unit-says Γᴹ = Unitᴷ-type {Γᵛ = with-con Γᴹ}

  whole-Unit-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → whole-Unit Γᴹ [ σᴹ ]ʷ ≡ω whole-Unit Δᴹ
  whole-Unit-[] σᴹ = Unitᴷ-[] (with-sub σᴹ)

Unit-with : {Γᴹ : Conᴹ Γ} → Tyᴹ Γᴹ zero Unit
Unit-with {Γᴹ = Γᴹ} = said-as Unitᶜ (whole-Unit Γᴹ) (whole-Unit-says Γᴹ)

small : Small
small = record
  { Emptyᴹ = Empty-with
  ; Empty[]ᴹ = λ {σᴹ = σᴹ} → said-moved _ (whole-Empty _) (whole-Empty-says _) σᴹ _ (whole-Empty-says _) (whole-Empty-[] σᴹ)
  ; no-caseᴹ = λ {Dᴹ = Dᴷ} Pᴷ uᴹ h d → O.no-caseᴹ {Dᴹ = raw Dᴷ} (raw Pᴷ) uᴹ (raw-is h) (raw-is d)
  ; no-case[]ᴹ = λ {Dᴹ = Dᴷ} {Xᴷ} {σᴹ} {Pᴷ} {uᴹ} h d e a f k h' d' → O.no-case[]ᴹ {Dᴹ = raw Dᴷ} {raw Xᴷ} {σᴹ} {raw Pᴷ} {uᴹ} (raw-is h) (raw-is d) (raw-is e) (raw-is a) (raw-is f) (raw-is k) (raw-is h') (raw-is d')
  ; Unitᴹ = Unit-with
  ; Unit[]ᴹ = λ {σᴹ = σᴹ} → said-moved _ (whole-Unit _) (whole-Unit-says _) σᴹ _ (whole-Unit-says _) (whole-Unit-[] σᴹ)
  ; unitᴹ = λ {Xᴹ = Xᴷ} e → O.unitᴹ {Xᴹ = raw Xᴷ} (raw-is e)
  ; unit[]ᴹ = λ {Xᴹ = Xᴷ} {Yᴷ} {σᴹ} e e' e'' → O.unit[]ᴹ {Xᴹ = raw Xᴷ} {raw Yᴷ} {σᴹ} (raw-is e) (raw-is e') (raw-is e'')
  ; one-caseᴹ = λ {Dᴹ = Dᴷ} Pᴷ h tᴹ uᴹ d → O.one-caseᴹ {Dᴹ = raw Dᴷ} (raw Pᴷ) (raw-is h) tᴹ uᴹ (raw-is d)
  ; one-case[]ᴹ = λ {Dᴹ = Dᴷ} {Xᴷ} {σᴹ} {Pᴷ} h {tᴹ} {uᴹ} d e a f k h' v d' →
      O.one-case[]ᴹ {Dᴹ = raw Dᴷ} {raw Xᴷ} {σᴹ} {raw Pᴷ} (raw-is h) {tᴹ} {uᴹ} (raw-is d) (raw-is e) (raw-is a) (raw-is f) (raw-is k) (raw-is h') (raw-is v) (raw-is d')
  ; one-case-unitᴹ = λ {Dᴹ = Dᴷ} {Pᴷ} h {tᴹ} e d d' → O.one-case-unitᴹ {Dᴹ = raw Dᴷ} {raw Pᴷ} (raw-is h) {tᴹ} (raw-is e) (raw-is d) (raw-is d')
  }
