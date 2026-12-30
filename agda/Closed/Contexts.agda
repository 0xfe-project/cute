module Closed.Contexts where

open import Equality
open import Syntax
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Closed.Base
open Substitutions substitutions public
open import Model.Contexts sorts substitutions public

record Extended (Γᴹ : Conᴹ Γ) {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) (γ : Sub ◇ (Γ ▷ A)) : Setω where
  constructor _,_
  field
    rest : on Γᴹ (p ∘ γ)
    last : of Aᴹ (p ∘ γ) rest (q refl [ γ ] refl)
open Extended public

record ExtendedI (Γᴹ : Conᴹ Γ) (γ : Sub ◇ (Γ ▷I)) : Setω where
  constructor _,_
  field
    restI : on Γᴹ (pI ∘ γ)
    lastI : End (qI [ γ ]I)
open ExtendedI public

onto-empty : {Γᴹ : Conᴹ Γ} {σ : Sub Γ ◇} {σᴹ : Subᴹ Γᴹ (con λ _ → ⊤ω) σ} → σ ≡ ε →
  _≡ω_ {A = Σω (Sub Γ ◇) (Subᴹ Γᴹ (con λ _ → ⊤ω))} (σ , σᴹ) (ε , sub λ _ _ → tt)
onto-empty refl = refl

contexts : Contexts
contexts = record
  { ◇ᴹ = con λ _ → ⊤ω
  ; εᴹ = sub λ _ _ → tt
  ; ε∘ᴹ = refl
  ; ◇ηᴹ = onto-empty ◇η
  ; _▷ᴹ_ = λ Γᴹ Aᴹ → con (Extended Γᴹ Aᴹ)
  ; pᴹ = sub λ γ γᴹ → rest γᴹ
  ; qᴹ = λ e → tm λ γ γᴹ → carry (λ X e → of (snd X) γ γᴹ (q (sym (fstω e)) [ γ ] refl)) (last γᴹ) (symω e)
  ; _,ᴹ_[_] = λ {t = t} σᴹ tᴹ e → sub λ γ γᴹ → at σᴹ γ γᴹ , cast (symω e) γ γᴹ (t [ γ ] refl) (value tᴹ γ γᴹ)
  ; ,∘ᴹ = λ { refl a → refl }
  ; p∘ᴹ = λ e → refl
  ; q[]ᴹ = λ { refl refl refl c → refl }
  ; pqᴹ = λ { refl b → refl }
  ; pq∘ᴹ = λ { refl refl c → refl }
  ; _▷Iᴹ = λ Γᴹ → con (ExtendedI Γᴹ)
  ; pIᴹ = sub λ γ γᴹ → restI γᴹ
  ; qIᴹ = int λ γ γᴹ → lastI γᴹ
  ; _,Iᴹ_ = λ σᴹ rᴹ → sub λ γ γᴹ → at σᴹ γ γᴹ , end rᴹ γ γᴹ
  ; startᴹ = int λ _ _ → at-start
  ; finishᴹ = int λ _ _ → at-finish
  ; ,I∘ᴹ = refl
  ; pI∘ᴹ = refl
  ; qI[]ᴹ = refl
  ; pqIᴹ = refl
  ; pqI∘ᴹ = refl
  ; start[]ᴹ = refl
  ; finish[]ᴹ = refl
  }
