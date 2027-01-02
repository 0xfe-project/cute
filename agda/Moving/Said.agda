module Moving.Said (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables using (Tyᶜ; _[_]ᶜ; Elem; here; _∣_)
open import Cubes.Kan Variables using (Moves)
open import Cubes.KanTypes Variables using (Tyᴷ; ty; raw; moves; moves-shift; keeps; Keeps; _∥ᴷ_)
open import Moving.Base Variables
open import Moving.Whole Variables
open import Valued.Contexts Variables using (Whole-ty; both)
open import Valued.Moves Variables using (Whole-kan; both)

plain : {Γᴹ : Conᴹ Γ} → Whole-kan (with-con Γᴹ) i → Whole-ty (with-con Γᴹ) i
plain X = both (Whole-kan.syn X) (raw (Whole-kan.val X))

-- The operations of a type, for a type that is given in another way and says the same about its elements
module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (R : Tyᶜ Γᴹ i A) (X : Whole-kan (with-con Γᴹ) i) where
  private
    here-ty : Whole-ty (with-con Γᴹ) i
    here-ty = both A R

    its-moves : plain X ≡ω here-ty → ∀ Ψ (γ : Sub _ Γ) (x : Elem Γᴹ Ψ γ) → Moves (here R x)
    its-moves e Ψ γ x = carry (λ Z _ → Moves (here (Whole-ty.val Z) x)) (moves (Whole-kan.val X) Ψ γ x) e

  said-as : plain X ≡ω here-ty → Tyᴷ Γᴹ i A
  raw (said-as e) = R
  moves (said-as e) = its-moves e
  moves-shift (said-as e) Ψ γ x Φ ρ = by e
    where
    by : ∀ {Z} (e : plain X ≡ω Z) → carry (λ Z _ → Moves (here (Whole-ty.val Z) x)) (moves (Whole-kan.val X) Ψ γ x) e ∥ᴷ ρ ≡
      carry (λ Z _ → Moves (here (Whole-ty.val Z) (x ∣ ρ))) (moves (Whole-kan.val X) Φ (γ ∘ ρ) (x ∣ ρ)) e
    by refl = moves-shift (Whole-kan.val X) Ψ γ x Φ ρ
  keeps (said-as e) Ψ γ x = by e
    where
    by : ∀ {Z} (e : plain X ≡ω Z) → Keeps (carry (λ Z _ → Moves (here (Whole-ty.val Z) x)) (moves (Whole-kan.val X) Ψ γ x) e)
    by refl = keeps (Whole-kan.val X) Ψ γ x

_[_]ʷ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} → Whole-kan (with-con Γᴹ) i → Subᴹ Δᴹ Γᴹ σ → Whole-kan (with-con Δᴹ) i
X [ σᴹ ]ʷ = both _ (Whole-kan.val X [ σᴹ ]Tᴹ)

said-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} (R : Tyᶜ Γᴹ i A) (X : Whole-kan (with-con Γᴹ) i) (e : plain X ≡ω both A R) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) (Y : Whole-kan (with-con Δᴹ) i)
  (e' : plain Y ≡ω both (A [ σ ]T) (R [ σᴹ ]ᶜ)) → X [ σᴹ ]ʷ ≡ω Y → said-as R X e [ σᴹ ]Tᴹ ≡ω said-as (R [ σᴹ ]ᶜ) Y e'
said-moved _ X refl σᴹ _ e' refl = refl

-- Such a type is equal to the type it is given by.
said-same : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (R : Tyᶜ Γᴹ i A) (X : Whole-kan (with-con Γᴹ) i) (e : plain X ≡ω both A R) → _≡ω_ {A = Whole-kan (with-con Γᴹ) i} (with-kan (said-as R X e)) X
said-same _ X refl = refl
