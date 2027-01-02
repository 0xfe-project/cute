import Cubes.Decisions

module Moving.Functions (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Functions
open import Cubes.Base Variables using (retype)
open import Cubes.KanTypes Variables using (raw)
open import Cubes.Functions Variables using (Πᶜ; lamᶜ; applied)
import Cubes.Functions
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
import Model.Functions
open import Valued.Contexts Variables using (pᵛ; both)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Functions Variables using (Πᵛ)
open import Valued.Families Variables using (familyᵛ)
open import Valued.FunctionType Variables decisions using (Πᴷ; Πᴷ-[]; Πᴷ-type)
open Model.Functions sorts substitutions contexts

private
  module O = Model.Functions.Functions (Cubes.Functions.functions Variables)

opaque
  unfolding type-of pᵛ Πᵛ

  whole-Π : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) → Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B → Whole-kan (with-con Γᴹ) i
  whole-Π {Γᴹ = Γᴹ} Aᴷ Bᴷ = Πᴷ {Γᵛ = with-con Γᴹ} (familyᵛ (with-kan Aᴷ) (with-kan Bᴷ))

  whole-Π-says : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) → plain (whole-Π Aᴷ Bᴷ) ≡ω both (Π A B) (Πᶜ (raw Aᴷ) (raw Bᴷ))
  whole-Π-says {Γᴹ = Γᴹ} Aᴷ Bᴷ = Πᴷ-type {Γᵛ = with-con Γᴹ} {F = familyᵛ (with-kan Aᴷ) (with-kan Bᴷ)}

  whole-Π-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) →
    whole-Π Aᴷ Bᴷ [ σᴹ ]ʷ ≡ω whole-Π (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ up Aᴷ σᴹ refl ]Tᴹ)
  whole-Π-[] Aᴷ Bᴷ σᴹ = Πᴷ-[] (familyᵛ (with-kan Aᴷ) (with-kan Bᴷ)) (with-sub σᴹ)

Π-with : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) → Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B → Tyᴹ Γᴹ i (Π A B)
Π-with Aᴷ Bᴷ = said-as (Πᶜ (raw Aᴷ) (raw Bᴷ)) (whole-Π Aᴷ Bᴷ) (whole-Π-says Aᴷ Bᴷ)

functions : Functions
functions = record
  { Πᴹ = Π-with
  ; lamᴹ = λ {Aᴹ = Aᴷ} {Bᴹ = Bᴷ} tᴹ e → O.lamᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ (raw-is e)
  ; appᴹ = λ {Aᴹ = Aᴷ} {Bᴹ = Bᴷ} tᴹ e uᴹ a d → O.appᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} tᴹ (raw-is e) uᴹ (raw-is a) (raw-is d)
  ; Π[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {σᴹ} l → said-moved _ (whole-Π Aᴷ Bᴷ) (whole-Π-says Aᴷ Bᴷ) σᴹ _ (whole-Π-says (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ up Aᴷ σᴹ refl ]Tᴹ)) (whole-Π-[] Aᴷ Bᴷ σᴹ)
  ; lam[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {tᴹ} {Cᴷ} {Xᴷ} {σᴹ} l e e' e'' → O.lam[]ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {tᴹ} {raw Cᴷ} {raw Xᴷ} {σᴹ} (raw-is l) (raw-is e) (raw-is e') (raw-is e'')
  ; app[]ᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Cᴷ} {Dᴷ} {Xᴷ} {tᴹ} {uᴹ} {σᴹ} l e a d e' f b g →
      O.app[]ᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Cᴷ} {raw Dᴷ} {raw Xᴷ} {tᴹ} {uᴹ} {σᴹ} (raw-is l) (raw-is e) (raw-is a) (raw-is d) (raw-is e') (raw-is f) (raw-is b) (raw-is g)
  ; Πβᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {Cᴷ} {Dᴷ} {tᴹ} {uᴹ} e e' a d → O.Πβᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {raw Cᴷ} {raw Dᴷ} {tᴹ} {uᴹ} (raw-is e) (raw-is e') (raw-is a) (raw-is d)
  ; Πηᴹ = λ {Aᴹ = Aᴷ} {Bᴷ} {tᴹ} l e a d → O.Πηᴹ {Aᴹ = raw Aᴷ} {raw Bᴷ} {tᴹ} (raw-is l) (raw-is e) (raw-is a) (raw-is d)
  }
