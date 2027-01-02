module Cubes.Parts (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables
open import Cubes.Decisions Variables using (⊥ᵖ)
open import Cubes.Impossible Variables
open import Cubes.Regions Variables
open import Cubes.Kan Variables using (Part; part; known-on; known; known-shift; _∣ᵖ_)

-- A value for a term that has one in a region. Where that is not everywhere, it needs variables.
record Completion {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) : Set (lev i) where
  constructor completion
  field
    completed : ∀ Φ (ρ : Φ ⇒ Ψ) t (P : Part (L ∥ ρ) t) → ((covers (known-on P) Φ id ≡ true → ⊥ᵖ) → Variables) → holds L Φ ρ t
    completed-shift : ∀ Φ (ρ : Φ ⇒ Ψ) t (P : Part (L ∥ ρ) t) v Φ' (δ : Φ' ⇒ Φ) v' → shift L Φ ρ t (completed Φ ρ t P v) Φ' δ ≡ completed Φ' (ρ ∘ δ) (t [ δ ] refl) (P ∣ᵖ δ) v'
    completed-reached : ∀ Φ (ρ : Φ ⇒ Ψ) t (P : Part (L ∥ ρ) t) v (f : covers (known-on P) Φ id ≡ true) → completed Φ ρ t P v ≡ known P Φ id f
open Completion public

-- The same element under an equal name
renamed : ∀ {Ψ Φ} {A : Ty (cube Ψ) i} (L : Local Ψ i A) {ρ : Φ ⇒ Ψ} {t u : Tm (cube Φ) (A [ ρ ]T)} → t ≡ u → holds L Φ ρ t → holds L Φ ρ u
renamed {Φ = Φ} L {ρ} e x = carry₀ (λ v _ → holds L Φ ρ v) x e

renamed-shift : ∀ {Ψ Φ} {A : Ty (cube Ψ) i} (L : Local Ψ i A) {ρ : Φ ⇒ Ψ} {t u : Tm (cube Φ) (A [ ρ ]T)} (e : t ≡ u) (x : holds L Φ ρ t) Φ' (δ : Φ' ⇒ Φ) →
  shift L Φ ρ u (renamed L e x) Φ' δ ≡ renamed L (cong (λ t → t [ δ ] refl) e) (shift L Φ ρ t x Φ' δ)
renamed-shift L refl x Φ' δ = refl

renamed-twice : ∀ {Ψ Φ} {A : Ty (cube Ψ) i} (L : Local Ψ i A) {ρ : Φ ⇒ Ψ} {t u w : Tm (cube Φ) (A [ ρ ]T)} (e : t ≡ u) (e' : u ≡ w) (x : holds L Φ ρ t) → renamed L e' (renamed L e x) ≡ renamed L (trans e e') x
renamed-twice L refl refl x = refl

second-case : ∀ {a b} → a or b ≡ true → (a ≡ true → ⊥ᵖ) → b ≡ true
second-case {true} e no = no-proof (no refl)
second-case {false} e no = e

or-cases : ∀ {a b} {Q : Prop} → (a ≡ true → Q) → (b ≡ true → Q) → a or b ≡ true → Q
or-cases {true} f g e = f e
or-cases {false} f g e = g e

by-case : ∀ {ℓ} {X : Set ℓ} {a b} → (a ≡ true → X) → (b ≡ true → X) → a or b ≡ true → Whether a → X
by-case f g h (it-is e) = f e
by-case f g h (it-is-not no) = g (second-case h no)

-- What is known in two regions, if it is the same where both are
module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {t : Tm (cube Ψ) A} (P Q : Part L t) (agree : ∀ Φ (ρ : Φ ⇒ Ψ) f g → known P Φ ρ f ≡ known Q Φ ρ g) where
  private
    on-either : ∀ Φ (ρ : Φ ⇒ Ψ) → covers (known-on P) Φ ρ or covers (known-on Q) Φ ρ ≡ true → Whether (covers (known-on P) Φ ρ) → holds L Φ ρ (t [ ρ ] refl)
    on-either Φ ρ = by-case (known P Φ ρ) (known Q Φ ρ)

    first : ∀ Φ (ρ : Φ ⇒ Ψ) h (d : Whether (covers (known-on P) Φ ρ)) f → on-either Φ ρ h d ≡ known P Φ ρ f
    first Φ ρ h (it-is _) f = refl
    first Φ ρ h (it-is-not no) f = nothing-equal (no f)

    second : ∀ Φ (ρ : Φ ⇒ Ψ) h (d : Whether (covers (known-on P) Φ ρ)) g → on-either Φ ρ h d ≡ known Q Φ ρ g
    second Φ ρ h (it-is f) g = agree Φ ρ f g
    second Φ ρ h (it-is-not _) g = refl

    either-region : Region Ψ
    either-region = region (λ Φ ρ → covers (known-on P) Φ ρ or covers (known-on Q) Φ ρ) λ Φ ρ h Φ' δ →
      or-cases {covers (known-on P) Φ ρ} (λ f → first-or (covers-stays (known-on P) Φ ρ f Φ' δ)) (λ g → second-or {covers (known-on P) Φ' (ρ ∘ δ)} (covers-stays (known-on Q) Φ ρ g Φ' δ)) h

    either-shift : ∀ Φ (ρ : Φ ⇒ Ψ) h (d : Whether (covers (known-on P) Φ ρ)) Φ' (δ : Φ' ⇒ Φ) → shift L Φ ρ (t [ ρ ] refl) (on-either Φ ρ h d) Φ' δ ≡
      on-either Φ' (ρ ∘ δ) (covers-stays either-region Φ ρ h Φ' δ) (whether (covers (known-on P) Φ' (ρ ∘ δ)))
    either-shift Φ ρ h (it-is f) Φ' δ = trans (known-shift P Φ ρ f Φ' δ) (sym (first Φ' (ρ ∘ δ) _ (whether (covers (known-on P) Φ' (ρ ∘ δ))) (covers-stays (known-on P) Φ ρ f Φ' δ)))
    either-shift Φ ρ h (it-is-not no) Φ' δ = trans (known-shift Q Φ ρ (second-case h no) Φ' δ)
      (sym (second Φ' (ρ ∘ δ) _ (whether (covers (known-on P) Φ' (ρ ∘ δ))) (covers-stays (known-on Q) Φ ρ (second-case h no) Φ' δ)))

  both-parts : Part L t
  both-parts = part either-region (λ Φ ρ h → on-either Φ ρ h (whether (covers (known-on P) Φ ρ))) (λ Φ ρ h → either-shift Φ ρ h (whether (covers (known-on P) Φ ρ)))

  known-first : ∀ Φ (ρ : Φ ⇒ Ψ) h f → known both-parts Φ ρ h ≡ known P Φ ρ f
  known-first Φ ρ h f = first Φ ρ h (whether (covers (known-on P) Φ ρ)) f

  known-second : ∀ Φ (ρ : Φ ⇒ Ψ) h g → known both-parts Φ ρ h ≡ known Q Φ ρ g
  known-second Φ ρ h g = second Φ ρ h (whether (covers (known-on P) Φ ρ)) g
