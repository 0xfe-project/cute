module Cubes.Universes (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Universes
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Universes sorts substitutions contexts

record Raised {ℓ} (A : Set ℓ) : Set (lsuc ℓ) where
  constructor raised
  field unraised : A
open Raised public

Uᶜ : {Γᴹ : Conᴹ Γ} (i : Nat) → Tyᴹ Γᴹ (suc i) (U i)
Uᶜ i = ty (λ Ψ γ x a → Local Ψ i (El a)) (λ Ψ γ x a L Φ ρ → L ∥ ρ) (λ _ _ _ _ _ → refl) (λ _ _ _ _ _ _ _ _ _ → refl)

-- Shifting along two replacements, when what holds is only equal to the shifted one
moved : {Ψ Φ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) (ρ : Φ ⇒ Ψ) {M : Local Φ i (A [ ρ ]T)} → L ∥ ρ ≡ M →
  ∀ u → holds L Ψ id u → holds M Φ id (u [ ρ ] refl)
moved {Ψ = Ψ} {Φ} L ρ e u uᴹ = carry₀ (λ M _ → holds M Φ id (u [ ρ ] refl)) (shift L Ψ id u uᴹ Φ ρ) e

moved-∘ : {Ψ Φ Φ' : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) (ρ : Φ ⇒ Ψ) (ρ' : Φ' ⇒ Φ) {M : Local Φ i (A [ ρ ]T)} {N : Local Φ' i (A [ ρ ∘ ρ' ]T)}
  (e : L ∥ ρ ≡ M) (e' : M ∥ ρ' ≡ N) (e'' : L ∥ (ρ ∘ ρ') ≡ N) → ∀ u (uᴹ : holds L Ψ id u) →
  moved M ρ' e' (u [ ρ ] refl) (moved L ρ e u uᴹ) ≡ moved L (ρ ∘ ρ') e'' u uᴹ
moved-∘ {Ψ = Ψ} {Φ} {Φ'} L ρ ρ' refl refl e'' u uᴹ = shift-∘ L Ψ id u uᴹ Φ ρ Φ' ρ'

Elᶜ : {Γᴹ : Conᴹ Γ} {a : Tm Γ (U i)} → Tmᴹ Γᴹ (Uᶜ i) a → Tyᴹ Γᴹ i (El a)
Elᶜ aᴹ = ty (λ Ψ γ x → holds (value aᴹ Ψ γ x) Ψ id) (λ Ψ γ x u uᴹ Φ ρ → moved (value aᴹ Ψ γ x) ρ (value-shift aᴹ Ψ γ x Φ ρ) u uᴹ)
  (λ Ψ γ x → shift-id (value aᴹ Ψ γ x) Ψ id)
  (λ Ψ γ x u uᴹ Φ ρ Φ' ρ' → moved-∘ (value aᴹ Ψ γ x) ρ ρ' (value-shift aᴹ Ψ γ x Φ ρ) (value-shift aᴹ Φ (γ ∘ ρ) (x ∣ ρ) Φ' ρ') (value-shift aᴹ Ψ γ x Φ' (ρ ∘ ρ')) u uᴹ)

codeᶜ : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Tmᴹ Γᴹ (Uᶜ i) (code A refl)
codeᶜ Aᴹ = tm (λ Ψ γ x → here Aᴹ x) (λ _ _ _ _ _ → refl)

-- What holds after each replacement determines what holds.
here-El : {Γᴹ : Conᴹ Γ} {a : Tm Γ (U i)} (aᴹ : Tmᴹ Γᴹ (Uᶜ i) a) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → here (Elᶜ aᴹ) x ≡ value aᴹ Ψ γ x
here-El {i = i} {a = a} aᴹ Ψ γ x = collect (pointwise λ Φ → pointwise λ ρ → value-shift aᴹ Ψ γ x Φ ρ) (λ Φ ρ Φ' ρ' → value-shift aᴹ Φ (γ ∘ ρ) (x ∣ ρ) Φ' ρ')
    (λ Φ ρ → of-id (Elᶜ aᴹ) Φ (γ ∘ ρ) (x ∣ ρ)) (λ Φ ρ → of-∘ (Elᶜ aᴹ) Φ (γ ∘ ρ) (x ∣ ρ))
  where
  L : Local Ψ i (El (a [ γ ] refl))
  L = value aᴹ Ψ γ x
  collect : {F : ∀ Φ (ρ : Φ ⇒ Ψ) → Local Φ i (El (a [ γ ∘ ρ ] refl))} → (λ Φ ρ → L ∥ ρ) ≡ F → (e : ∀ Φ ρ Φ' ρ' → F Φ ρ ∥ ρ' ≡ F Φ' (ρ ∘ ρ')) → ∀ b c →
    _≡_ {A = Local Ψ i (El (a [ γ ] refl))} (local (λ Φ ρ → holds (F Φ ρ) Φ id) (λ Φ ρ u uᴹ Φ' ρ' → moved (F Φ ρ) ρ' (e Φ ρ Φ' ρ') u uᴹ) b c) L
  collect refl e b c = refl

Upᶜ : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ (suc i) (Up A)
Upᶜ Aᴹ = ty (λ Ψ γ x u → Raised (of Aᴹ Ψ γ x (lower u refl refl)))
  (λ Ψ γ x u uᴹ Φ ρ → raised (of-shift Aᴹ Ψ γ x (lower u refl refl) (unraised uᴹ) Φ ρ))
  (λ Ψ γ x u uᴹ → cong raised (of-id Aᴹ Ψ γ x (lower u refl refl) (unraised uᴹ)))
  (λ Ψ γ x u uᴹ Φ ρ Φ' ρ' → cong raised (of-∘ Aᴹ Ψ γ x (lower u refl refl) (unraised uᴹ) Φ ρ Φ' ρ'))

module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} where

  open-up : {X : Ty Γ (suc i)} {Xᴹ : Tyᴹ Γᴹ (suc i) X} (e : Xᴹ is Upᶜ Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) s → of Xᴹ Ψ γ x s →
    of Aᴹ Ψ γ x (lower s (cong (_[ γ ]T) (fstω e)) refl)
  open-up e Ψ γ x s sᴹ = carry (λ X e → (s : Tm (cube Ψ) (fst X [ γ ]T)) → of (snd X) Ψ γ x s → of Aᴹ Ψ γ x (lower s (cong (_[ γ ]T) (sym (fstω e))) refl))
    (λ s sᴹ → unraised sᴹ) (symω e) s sᴹ

  open-up-shift : {X : Ty Γ (suc i)} {Xᴹ : Tyᴹ Γᴹ (suc i) X} (e : Xᴹ is Upᶜ Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) s (sᴹ : of Xᴹ Ψ γ x s) Φ (ρ : Φ ⇒ Ψ) →
    of-shift Aᴹ Ψ γ x (lower s (cong (_[ γ ]T) (fstω e)) refl) (open-up {Xᴹ = Xᴹ} e Ψ γ x s sᴹ) Φ ρ
      ≡ open-up {Xᴹ = Xᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (s [ ρ ] refl) (of-shift Xᴹ Ψ γ x s sᴹ Φ ρ)
  open-up-shift refl Ψ γ x s sᴹ Φ ρ = refl

  lowerᶜ : {D : Ty Γ i} {X : Ty Γ (suc i)} {t : Tm Γ X} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Γᴹ (suc i) X} → Tmᴹ Γᴹ Xᴹ t →
    (e : Xᴹ is Upᶜ Aᴹ) (d : Dᴹ is Aᴹ) → Tmᴹ Γᴹ Dᴹ (lower t (fstω e) (fstω d))
  lowerᶜ {t = t} {Dᴹ} {Xᴹ} tᴹ e d = retype {t = lower t (fstω e) refl} {Aᴹ = Aᴹ} {Bᴹ = Dᴹ} d (tm (λ Ψ γ x → open-up {Xᴹ = Xᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x))
    (λ Ψ γ x Φ ρ → trans (open-up-shift {Xᴹ = Xᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x) Φ ρ)
      (cong (open-up {Xᴹ = Xᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (t [ γ ∘ ρ ] refl)) (value-shift tᴹ Ψ γ x Φ ρ))))

  raiseᶜ : {t : Tm Γ A} → Tmᴹ Γᴹ Aᴹ t → Tmᴹ Γᴹ (Upᶜ Aᴹ) (raise t refl)
  raiseᶜ tᴹ = tm (λ Ψ γ x → raised (value tᴹ Ψ γ x)) (λ Ψ γ x Φ ρ → cong raised (value-shift tᴹ Ψ γ x Φ ρ))

universes : Universes
universes = record
  { Uᴹ = Uᶜ
  ; Elᴹ = Elᶜ
  ; codeᴹ = λ Aᴹ e → retype {Aᴹ = Uᶜ _} e (codeᶜ Aᴹ)
  ; U[]ᴹ = refl
  ; El[]ᴹ = λ e → refl
  ; code[]ᴹ = λ { refl refl e'' → refl }
  ; Elcodeᴹ = λ e → refl
  ; codeElᴹ = λ { {tᴹ = tᴹ} refl e' → tm-equal _ _ (here-El tᴹ) }
  ; Upᴹ = Upᶜ
  ; raiseᴹ = λ {Aᴹ = Aᴹ} tᴹ e → retype {Aᴹ = Upᶜ Aᴹ} e (raiseᶜ {Aᴹ = Aᴹ} tᴹ)
  ; lowerᴹ = λ {Aᴹ = Aᴹ} tᴹ e d → lowerᶜ {Aᴹ = Aᴹ} tᴹ e d
  ; Up[]ᴹ = refl
  ; raise[]ᴹ = λ { refl refl e'' → refl }
  ; lower[]ᴹ = λ { refl refl refl e'' d' → refl }
  ; Upβᴹ = λ { refl e' refl d' → refl }
  ; Upηᴹ = λ { refl refl refl e'' → refl }
  }
