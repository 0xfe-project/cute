module Cubes.Marked (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Marked
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Marked sorts substitutions contexts

private variable
  m : Nat

record WithMark {ℓ} (A : Set ℓ) : Set ℓ where
  constructor with-mark
  field without-mark : A
open WithMark public

Markedᶜ : (m : Nat) {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i (Marked m A)
Markedᶜ m Aᴹ = ty (λ Ψ γ x u → WithMark (of Aᴹ Ψ γ x (unmark u refl refl)))
  (λ Ψ γ x u uᴹ Φ ρ → with-mark (of-shift Aᴹ Ψ γ x (unmark u refl refl) (without-mark uᴹ) Φ ρ))
  (λ Ψ γ x u uᴹ → cong with-mark (of-id Aᴹ Ψ γ x (unmark u refl refl) (without-mark uᴹ)))
  (λ Ψ γ x u uᴹ Φ ρ Φ' ρ' → cong with-mark (of-∘ Aᴹ Ψ γ x (unmark u refl refl) (without-mark uᴹ) Φ ρ Φ' ρ'))

module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} where

  open-mark : {X : Ty Γ i} {Xᴹ : Tyᴹ Γᴹ i X} (e : Xᴹ is Markedᶜ m Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) s → of Xᴹ Ψ γ x s →
    of Aᴹ Ψ γ x (unmark s (cong (_[ γ ]T) (fstω e)) refl)
  open-mark e Ψ γ x s sᴹ = carry (λ X e → (s : Tm (cube Ψ) (fst X [ γ ]T)) → of (snd X) Ψ γ x s → of Aᴹ Ψ γ x (unmark s (cong (_[ γ ]T) (sym (fstω e))) refl))
    (λ s sᴹ → without-mark sᴹ) (symω e) s sᴹ

  open-mark-shift : {X : Ty Γ i} {Xᴹ : Tyᴹ Γᴹ i X} (e : Xᴹ is Markedᶜ m Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) s (sᴹ : of Xᴹ Ψ γ x s) Φ (ρ : Φ ⇒ Ψ) →
    of-shift Aᴹ Ψ γ x (unmark s (cong (_[ γ ]T) (fstω e)) refl) (open-mark {Xᴹ = Xᴹ} e Ψ γ x s sᴹ) Φ ρ
      ≡ open-mark {Xᴹ = Xᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (s [ ρ ] refl) (of-shift Xᴹ Ψ γ x s sᴹ Φ ρ)
  open-mark-shift refl Ψ γ x s sᴹ Φ ρ = refl

  unmarkᶜ : {D : Ty Γ i} {X : Ty Γ i} {t : Tm Γ X} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Γᴹ i X} → Tmᴹ Γᴹ Xᴹ t →
    (e : Xᴹ is Markedᶜ m Aᴹ) (d : Dᴹ is Aᴹ) → Tmᴹ Γᴹ Dᴹ (unmark t (fstω e) (fstω d))
  unmarkᶜ {t = t} {Dᴹ} {Xᴹ} tᴹ e d = retype {t = unmark t (fstω e) refl} {Aᴹ = Aᴹ} {Bᴹ = Dᴹ} d (tm (λ Ψ γ x → open-mark {Xᴹ = Xᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x))
    (λ Ψ γ x Φ ρ → trans (open-mark-shift {Xᴹ = Xᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x) Φ ρ)
      (cong (open-mark {Xᴹ = Xᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (t [ γ ∘ ρ ] refl)) (value-shift tᴹ Ψ γ x Φ ρ))))

  markᶜ : {t : Tm Γ A} → Tmᴹ Γᴹ Aᴹ t → Tmᴹ Γᴹ (Markedᶜ m Aᴹ) (mark t refl)
  markᶜ tᴹ = tm (λ Ψ γ x → with-mark (value tᴹ Ψ γ x)) (λ Ψ γ x Φ ρ → cong with-mark (value-shift tᴹ Ψ γ x Φ ρ))

marked-types : MarkedTypes
marked-types = record
  { Markedᴹ = λ m Aᴹ → Markedᶜ m Aᴹ
  ; markᴹ = λ {Aᴹ = Aᴹ} tᴹ e → retype {Aᴹ = Markedᶜ _ Aᴹ} e (markᶜ {Aᴹ = Aᴹ} tᴹ)
  ; unmarkᴹ = λ {Aᴹ = Aᴹ} tᴹ e d → unmarkᶜ {Aᴹ = Aᴹ} tᴹ e d
  ; Marked[]ᴹ = refl
  ; mark[]ᴹ = λ { refl refl e'' → refl }
  ; unmark[]ᴹ = λ { refl refl refl e'' d' → refl }
  ; Markedβᴹ = λ { refl e' refl d' → refl }
  ; Markedηᴹ = λ { refl refl refl e'' → refl }
  }
