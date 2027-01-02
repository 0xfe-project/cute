import Cubes.Decisions

module Moving.Marked (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Marked
open import Cubes.Base Variables using (Tyᶜ; Tmᶜ; Elem; retype; tm-equal)
open import Cubes.KanTypes Variables using (raw)
open import Cubes.Marked Variables using (Markedᶜ)
import Cubes.Marked
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
import Model.Marked
open import Valued.Contexts Variables using (pᵛ; both)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Marked Variables using (Markedᵛ)
open import Valued.MarkedType Variables decisions using (Markedᴷ; Markedᴷ-[]; Markedᴷ-type)
open Model.Marked sorts substitutions contexts

private variable
  m : Nat

private
  module O = Model.Marked.MarkedTypes (Cubes.Marked.marked-types Variables)

opaque
  unfolding type-of pᵛ Markedᵛ

  whole-Marked : (m : Nat) {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Whole-kan (with-con Γᴹ) i
  whole-Marked m {Γᴹ = Γᴹ} Aᴷ = Markedᴷ {Γᵛ = with-con Γᴹ} m (with-kan Aᴷ)

  whole-Marked-says : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) → plain (whole-Marked m Aᴷ) ≡ω both (Marked m A) (Markedᶜ m (raw Aᴷ))
  whole-Marked-says {Γᴹ = Γᴹ} Aᴷ = Markedᴷ-type {Γᵛ = with-con Γᴹ} {A = with-kan Aᴷ}

  whole-Marked-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → whole-Marked m Aᴷ [ σᴹ ]ʷ ≡ω whole-Marked m (Aᴷ [ σᴹ ]Tᴹ)
  whole-Marked-[] Aᴷ σᴹ = Markedᴷ-[] (with-kan Aᴷ) (with-sub σᴹ)

Marked-with : (m : Nat) {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i (Marked m A)
Marked-with m Aᴷ = said-as (Markedᶜ m (raw Aᴷ)) (whole-Marked m Aᴷ) (whole-Marked-says Aᴷ)

marked-types : MarkedTypes
marked-types = record
  { Markedᴹ = λ m Aᴹ → Marked-with m Aᴹ
  ; markᴹ = λ {Xᴹ = Xᴷ} {Aᴹ = Aᴷ} tᴹ e → O.markᴹ {Xᴹ = raw Xᴷ} {Aᴹ = raw Aᴷ} tᴹ (raw-is e)
  ; unmarkᴹ = λ {Xᴹ = Xᴷ} {Dᴹ = Dᴷ} {Aᴹ = Aᴷ} tᴹ e d → O.unmarkᴹ {Xᴹ = raw Xᴷ} {Dᴹ = raw Dᴷ} {Aᴹ = raw Aᴷ} tᴹ (raw-is e) (raw-is d)
  ; Marked[]ᴹ = λ {Aᴹ = Aᴷ} {σᴹ = σᴹ} → said-moved _ (whole-Marked _ Aᴷ) (whole-Marked-says Aᴷ) σᴹ _ (whole-Marked-says (Aᴷ [ σᴹ ]Tᴹ)) (whole-Marked-[] Aᴷ σᴹ)
  ; mark[]ᴹ = λ {Aᴹ = Aᴷ} {tᴹ} {Xᴷ} {Yᴷ} {σᴹ} e e' e'' → O.mark[]ᴹ {Aᴹ = raw Aᴷ} {tᴹ} {raw Xᴷ} {raw Yᴷ} {σᴹ} (raw-is e) (raw-is e') (raw-is e'')
  ; unmark[]ᴹ = λ {Aᴹ = Aᴷ} {Dᴷ} {Xᴷ} {Yᴷ} {tᴹ} {σᴹ} e d e' e'' d' → O.unmark[]ᴹ {Aᴹ = raw Aᴷ} {raw Dᴷ} {raw Xᴷ} {raw Yᴷ} {tᴹ} {σᴹ} (raw-is e) (raw-is d) (raw-is e') (raw-is e'') (raw-is d')
  ; Markedβᴹ = λ {Aᴹ = Aᴷ} {Dᴷ} {tᴹ} {Xᴷ} e e' d d' → O.Markedβᴹ {Aᴹ = raw Aᴷ} {raw Dᴷ} {tᴹ} {raw Xᴷ} (raw-is e) (raw-is e') (raw-is d) (raw-is d')
  ; Markedηᴹ = λ {Aᴹ = Aᴷ} {Dᴷ} {Xᴷ} {Yᴷ} {tᴹ} e d e' e'' → O.Markedηᴹ {Aᴹ = raw Aᴷ} {raw Dᴷ} {raw Xᴷ} {raw Yᴷ} {tᴹ} (raw-is e) (raw-is d) (raw-is e') (raw-is e'')
  }
