import Cubes.Decisions

module Moving.Universes (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Universes
open import Cubes.Base Variables using (Tyᶜ; Tmᶜ; Elem; retype; tm-equal)
open import Cubes.KanTypes Variables using (raw)
open import Cubes.KanUniverse Variables using (Uʳ; codeʷ; Elʷ; El-code; code-El)
open import Cubes.Universes Variables using (Upᶜ)
import Cubes.Universes
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
import Model.Universes
open import Valued.Contexts Variables using (pᵛ; both)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Raised Variables using (Upᵛ)
open import Valued.Codes Variables using (Uᵛ)
open import Valued.RaisedType Variables decisions using (Upᴷ; Upᴷ-[]; Upᴷ-type)
open import Valued.UniverseType Variables decisions using (Uᴷ; Uᴷ-type; Uᴷ-[])
open Model.Universes sorts substitutions contexts

private
  module O = Model.Universes.Universes (Cubes.Universes.universes Variables)

opaque
  unfolding type-of pᵛ Upᵛ Uᵛ

  whole-Up : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Whole-kan (with-con Γᴹ) (suc i)
  whole-Up {Γᴹ = Γᴹ} Aᴷ = Upᴷ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ)

  whole-Up-says : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) → plain (whole-Up Aᴷ) ≡ω both (Up A) (Upᶜ (raw Aᴷ))
  whole-Up-says {Γᴹ = Γᴹ} Aᴷ = Upᴷ-type {Γᵛ = with-con Γᴹ} {A = with-kan Aᴷ}

  whole-Up-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → whole-Up Aᴷ [ σᴹ ]ʷ ≡ω whole-Up (Aᴷ [ σᴹ ]Tᴹ)
  whole-Up-[] Aᴷ σᴹ = Upᴷ-[] (with-kan Aᴷ) (with-sub σᴹ)

  whole-U : (Γᴹ : Conᴹ Γ) (i : Nat) → Whole-kan (with-con Γᴹ) (suc i)
  whole-U Γᴹ i = Uᴷ {Γᵛ = with-con Γᴹ} i

  whole-U-says : (Γᴹ : Conᴹ Γ) (i : Nat) → plain (whole-U Γᴹ i) ≡ω both (U i) (Uʳ i)
  whole-U-says Γᴹ i = Uᴷ-type {Γᵛ = with-con Γᴹ} {i = i}

  whole-U-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} (i : Nat) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → whole-U Γᴹ i [ σᴹ ]ʷ ≡ω whole-U Δᴹ i
  whole-U-[] i σᴹ = Uᴷ-[] i (with-sub σᴹ)

Up-with : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ (suc i) (Up A)
Up-with Aᴷ = said-as (Upᶜ (raw Aᴷ)) (whole-Up Aᴷ) (whole-Up-says Aᴷ)

U-with : {Γᴹ : Conᴹ Γ} (i : Nat) → Tyᴹ Γᴹ (suc i) (U i)
U-with {Γᴹ = Γᴹ} i = said-as (Uʳ i) (whole-U Γᴹ i) (whole-U-says Γᴹ i)

universes : Universes
universes = record
  { Uᴹ = U-with
  ; Elᴹ = Elʷ
  ; codeᴹ = λ {Xᴹ = Xᴷ} Aᴷ e → retype {Aᴹ = Uʳ _} {raw Xᴷ} (raw-is e) (codeʷ Aᴷ)
  ; U[]ᴹ = λ {i = i} {σᴹ = σᴹ} → said-moved _ (whole-U _ i) (whole-U-says _ i) σᴹ _ (whole-U-says _ i) (whole-U-[] i σᴹ)
  ; El[]ᴹ = λ e → refl
  ; code[]ᴹ = λ { refl refl e'' → refl }
  ; Elcodeᴹ = λ {Aᴹ = Aᴷ} e → El-code Aᴷ
  ; codeElᴹ = λ { {tᴹ = tᴹ} refl e' → code-El tᴹ }
  ; Upᴹ = Up-with
  ; raiseᴹ = λ {Xᴹ = Xᴷ} {Aᴹ = Aᴷ} tᴹ e → O.raiseᴹ {Xᴹ = raw Xᴷ} {Aᴹ = raw Aᴷ} tᴹ (raw-is e)
  ; lowerᴹ = λ {Xᴹ = Xᴷ} {Dᴹ = Dᴷ} {Aᴹ = Aᴷ} tᴹ e d → O.lowerᴹ {Xᴹ = raw Xᴷ} {Dᴹ = raw Dᴷ} {Aᴹ = raw Aᴷ} tᴹ (raw-is e) (raw-is d)
  ; Up[]ᴹ = λ {Aᴹ = Aᴷ} {σᴹ = σᴹ} → said-moved _ (whole-Up Aᴷ) (whole-Up-says Aᴷ) σᴹ _ (whole-Up-says (Aᴷ [ σᴹ ]Tᴹ)) (whole-Up-[] Aᴷ σᴹ)
  ; raise[]ᴹ = λ {Aᴹ = Aᴷ} {tᴹ} {Xᴷ} {Yᴷ} {σᴹ} e e' e'' → O.raise[]ᴹ {Aᴹ = raw Aᴷ} {tᴹ} {raw Xᴷ} {raw Yᴷ} {σᴹ} (raw-is e) (raw-is e') (raw-is e'')
  ; lower[]ᴹ = λ {Aᴹ = Aᴷ} {Dᴷ} {Xᴷ} {Yᴷ} {tᴹ} {σᴹ} e d e' e'' d' → O.lower[]ᴹ {Aᴹ = raw Aᴷ} {raw Dᴷ} {raw Xᴷ} {raw Yᴷ} {tᴹ} {σᴹ} (raw-is e) (raw-is d) (raw-is e') (raw-is e'') (raw-is d')
  ; Upβᴹ = λ {Aᴹ = Aᴷ} {Dᴷ} {tᴹ} {Xᴷ} e e' d d' → O.Upβᴹ {Aᴹ = raw Aᴷ} {raw Dᴷ} {tᴹ} {raw Xᴷ} (raw-is e) (raw-is e') (raw-is d) (raw-is d')
  ; Upηᴹ = λ {Aᴹ = Aᴷ} {Dᴷ} {Xᴷ} {Yᴷ} {tᴹ} e d e' e'' → O.Upηᴹ {Aᴹ = raw Aᴷ} {raw Dᴷ} {raw Xᴷ} {raw Yᴷ} {tᴹ} (raw-is e) (raw-is d) (raw-is e') (raw-is e'')
  }
