import Cubes.Decisions

module Moving.Small (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Small
open import Cubes.KanTypes Variables using (raw)
open import Model.Sorts using (Σω; _,_)
open import Cubes.Base Variables using (retype; tm-equal; Tyᶜ; Tmᶜ; _[_]ᶜ; pulled)
open import Cubes.Small Variables using (Emptyᶜ; Unitᶜ; no-caseᶜ; unitᶜ; one-caseᶜ; one-caseᶜ-unit; one-case-moved)
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
import Model.Small
open import Valued.Contexts Variables using (pᵛ; both)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Small Variables using (Emptyᵛ; Unitᵛ)
open import Valued.SmallTypes Variables decisions using (Emptyᴷ; Emptyᴷ-[]; Emptyᴷ-type; Unitᴷ; Unitᴷ-[]; Unitᴷ-type)
open Model.Small sorts substitutions contexts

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

-- A term moved after it was seen in an equal type is the moved term in an equal type.
retyped-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A B : Ty Γ i} {C : Ty Δ i} {R : Tyᶜ Γᴹ i A} {S : Tyᶜ Γᴹ i B} {T : Tyᶜ Δᴹ i C} {t : Tm Γ A} (tᴹ : Tmᶜ Γᴹ R t) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ)
  (e : _≡ω_ {A = Σω (Ty Γ i) (Tyᶜ Γᴹ i)} (B , S) (A , R)) (e' : _≡ω_ {A = Σω (Ty Δ i) (Tyᶜ Δᴹ i)} (C , T) (B [ σ ]T , S [ σᴹ ]ᶜ)) (e'' : _≡ω_ {A = Σω (Ty Δ i) (Tyᶜ Δᴹ i)} (C , T) (A [ σ ]T , R [ σᴹ ]ᶜ)) →
  retype {Aᴹ = S [ σᴹ ]ᶜ} e' (pulled {Aᴹ = S} (retype {Aᴹ = R} e tᴹ) σᴹ) ≡ω retype {Aᴹ = R [ σᴹ ]ᶜ} e'' (pulled {Aᴹ = R} tᴹ σᴹ)
retyped-moved tᴹ σᴹ refl refl e'' = refl

small : Small
small = record
  { Emptyᴹ = Empty-with
  ; Empty[]ᴹ = λ {σᴹ = σᴹ} → said-moved _ (whole-Empty _) (whole-Empty-says _) σᴹ _ (whole-Empty-says _) (whole-Empty-[] σᴹ)
  ; no-caseᴹ = λ Pᴷ uᴹ h d → retype {Aᴹ = raw (Pᴷ [ one uᴹ h ]Tᴹ)} (raw-is d) (no-caseᶜ Pᴷ uᴹ)
  ; no-case[]ᴹ = λ { h refl refl a f k h' d' → refl }
  ; Unitᴹ = Unit-with
  ; Unit[]ᴹ = λ {σᴹ = σᴹ} → said-moved _ (whole-Unit _) (whole-Unit-says _) σᴹ _ (whole-Unit-says _) (whole-Unit-[] σᴹ)
  ; unitᴹ = λ e → retype {Aᴹ = Unitᶜ} (raw-is e) unitᶜ
  ; unit[]ᴹ = λ {Xᴹ = Xᴷ} {Yᴷ} {σᴹ} e e' e'' → retyped-moved {R = Unitᶜ} {raw Xᴷ} {raw Yᴷ} unitᶜ σᴹ (raw-is e) (raw-is e') (raw-is e'')
  ; one-caseᴹ = λ Pᴷ h tᴹ uᴹ d → retype {Aᴹ = raw (Pᴷ [ one uᴹ h ]Tᴹ)} (raw-is d) (one-caseᶜ Pᴷ tᴹ uᴹ)
  ; one-case[]ᴹ = λ { {σᴹ = σᴹ} {Pᴷ} h {tᴹ} {uᴹ} refl refl a f k h' v d' → tm-equal _ _ λ Ψ γ x → one-case-moved Pᴷ tᴹ σᴹ uᴹ Ψ γ x }
  ; one-case-unitᴹ = λ { {Pᴹ = Pᴷ} h {tᴹ} e refl d' → tm-equal _ _ λ Ψ γ x → one-caseᶜ-unit Pᴷ tᴹ Ψ γ x }
  }
