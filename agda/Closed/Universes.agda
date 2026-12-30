module Closed.Universes where

open import Equality
open import Syntax
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Closed.Base
open import Closed.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Universes sorts substitutions contexts

record Raised {ℓ} (A : Set ℓ) : Set (lsuc ℓ) where
  constructor raised
  field unraised : A
open Raised

Upᶜ : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ (suc i) (Up A)
Upᶜ Aᴹ = ty λ γ γᴹ t → Raised (of Aᴹ γ γᴹ (lower t refl refl))

lowered : {Γᴹ : Conᴹ Γ} {A D : Ty Γ i} {X : Ty Γ (suc i)} {t : Tm Γ X} {Aᴹ : Tyᴹ Γᴹ i A} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Γᴹ (suc i) X} → Tmᴹ Γᴹ Xᴹ t →
  (e : Xᴹ is Upᶜ Aᴹ) (d : Dᴹ is Aᴹ) → Tmᴹ Γᴹ Dᴹ (lower t (fstω e) (fstω d))
lowered {t = t} {Aᴹ} tᴹ e d = tm λ γ γᴹ → cast d γ γᴹ (lower (t [ γ ] refl) (cong (_[ γ ]T) (fstω e)) refl) (
  carry (λ X e → (s : Tm ◇ (fst X [ γ ]T)) → of (snd X) γ γᴹ s → of Aᴹ γ γᴹ (lower s (cong (_[ γ ]T) (sym (fstω e))) refl))
    (λ s sᴹ → unraised sᴹ) (symω e) (t [ γ ] refl) (value tᴹ γ γᴹ))

universes : Universes
universes = record
  { Uᴹ = λ i → ty λ _ _ a → Tm ◇ (El a) → Set (lev i)
  ; Elᴹ = λ aᴹ → ty λ γ γᴹ → value aᴹ γ γᴹ
  ; codeᴹ = λ {A = A} Aᴹ e → tm λ γ γᴹ → cast e γ γᴹ (code (A [ γ ]T) refl) (of Aᴹ γ γᴹ)
  ; U[]ᴹ = refl
  ; El[]ᴹ = λ e → refl
  ; code[]ᴹ = λ { refl refl e'' → refl }
  ; Elcodeᴹ = λ e → refl
  ; codeElᴹ = λ { refl e' → refl }
  ; Upᴹ = Upᶜ
  ; raiseᴹ = λ {t = t} tᴹ e → tm λ γ γᴹ → cast e γ γᴹ (raise (t [ γ ] refl) refl) (raised (value tᴹ γ γᴹ))
  ; lowerᴹ = λ {Aᴹ = Aᴹ} tᴹ e d → lowered {Aᴹ = Aᴹ} tᴹ e d
  ; Up[]ᴹ = refl
  ; raise[]ᴹ = λ { refl refl e'' → refl }
  ; lower[]ᴹ = λ { refl refl refl e'' d' → refl }
  ; Upβᴹ = λ { refl e' refl d' → refl }
  ; Upηᴹ = λ { refl refl refl e'' → refl }
  }
