module Moving.Placed (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables using (Tyᶜ; ty; Tmᶜ; tm; value; value-shift; of; of-shift; of-id; of-∘; _∣_)
open import Cubes.KanTypes Variables using (Tyᴷ; raw)
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
open import Valued.Contexts Variables using (Whole-ty; Whole-tm; both)
open import Valued.Moves Variables using (Whole-kan; both)

-- A type or a term that is given together with its context, at the type or term without values that it is equal to
module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {B : Ty Γ i} (R : Tyᶜ Γᴹ i B) where
  ty-at : {A : Ty Γ i} → B ≡ A → Tyᶜ Γᴹ i A
  of (ty-at e) Ψ γ x = carry₀ (λ A _ → Tm _ (A [ γ ]T) → Set _) (of R Ψ γ x) e
  of-shift (ty-at e) Ψ γ x t v Φ ρ = carry₀ (λ A e → (t : Tm _ (A [ γ ]T)) → of (ty-at e) Ψ γ x t → of (ty-at e) Φ (γ ∘ ρ) (x ∣ ρ) (t [ ρ ] refl)) (λ t v → of-shift R Ψ γ x t v Φ ρ) e t v
  of-id (ty-at e) = by e
    where
    by : {A : Ty Γ i} (e : B ≡ A) → ∀ Ψ γ x (t : Tm _ (A [ γ ]T)) (v : of (ty-at e) Ψ γ x t) → of-shift (ty-at e) Ψ γ x t v Ψ id ≡ v
    by refl = of-id R
  of-∘ (ty-at e) = by e
    where
    by : {A : Ty Γ i} (e : B ≡ A) → ∀ Ψ γ x (t : Tm _ (A [ γ ]T)) (v : of (ty-at e) Ψ γ x t) Φ ρ Φ' ρ' →
      of-shift (ty-at e) Φ (γ ∘ ρ) (x ∣ ρ) (t [ ρ ] refl) (of-shift (ty-at e) Ψ γ x t v Φ ρ) Φ' ρ' ≡ of-shift (ty-at e) Ψ γ x t v Φ' (ρ ∘ ρ')
    by refl = of-∘ R

  ty-at-is : {A : Ty Γ i} (e : B ≡ A) → _≡ω_ {A = Whole-ty (with-con Γᴹ) i} (both B R) (both A (ty-at e))
  ty-at-is refl = refl

kan-at : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (X : Whole-kan (with-con Γᴹ) i) → Whole-kan.syn X ≡ A → Tyᴹ Γᴹ i A
kan-at X e = said-as (ty-at (raw (Whole-kan.val X)) e) X (ty-at-is (raw (Whole-kan.val X)) e)

kan-at-is : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (X : Whole-kan (with-con Γᴹ) i) (e : Whole-kan.syn X ≡ A) → with-kan (kan-at X e) ≡ω X
kan-at-is X e = said-same (ty-at (raw (Whole-kan.val X)) e) X (ty-at-is (raw (Whole-kan.val X)) e)

tm-at : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {t : Tm Γ A} (u : Whole-tm (with-con Γᴹ) (with-ty Aᴷ)) → Whole-tm.syn u ≡ t → Tmᴹ Γᴹ Aᴷ t
value (tm-at Aᴷ u e) Ψ γ x = carry₀ (λ t _ → of (raw Aᴷ) Ψ γ x (t [ γ ] refl)) (value (Whole-tm.val u) Ψ γ x) e
value-shift (tm-at {Γ = Γ} {A = A} Aᴷ u e) = by e
  where
  by : {t : Tm Γ A} (e : Whole-tm.syn u ≡ t) → ∀ Ψ γ x Φ ρ → of-shift (raw Aᴷ) Ψ γ x (t [ γ ] refl) (value (tm-at Aᴷ u e) Ψ γ x) Φ ρ ≡ value (tm-at Aᴷ u e) Φ (γ ∘ ρ) (x ∣ ρ)
  by refl = value-shift (Whole-tm.val u)

tm-at-is : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {t : Tm Γ A} (u : Whole-tm (with-con Γᴹ) (with-ty Aᴷ)) (e : Whole-tm.syn u ≡ t) → _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Aᴷ)} (both t (tm-at Aᴷ u e)) u
tm-at-is Aᴷ u refl = refl
