module Cubes.Small (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Small
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Partial Variables
open import Cubes.Impossible Variables using (nothing-from; nothing-equal)
open import Cubes.Decisions Variables using (⊥ᵖ)
open import Cubes.Regions Variables using (nowhere; true; false)
open import Cubes.Kan Variables using (Part; part)
open import Cubes.KanTypes Variables using (Tyᴷ; raw; _[_]ᴷ; complete-at; complete-at-shift; complete-at-reached)

-- An element of the empty type needs variables.
data Never : Set where
  from-variables : Variables → Never

the-variables : Never → Variables
the-variables (from-variables v) = v

never-equal : (a b : Never) → a ≡ b
never-equal (from-variables v) (from-variables w) = refl

Emptyᶜ : {Γᴹ : Conᴹ Γ} → Tyᴹ Γᴹ zero Empty
Emptyᶜ = ty (λ _ _ _ _ → Never) (λ _ _ _ _ v _ _ → v) (λ _ _ _ _ _ → refl) (λ _ _ _ _ _ _ _ _ _ → refl)

not-inside : false ≡ true → ⊥ᵖ
not-inside ()

-- Nothing is known about a term.
unknown-part : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {t : Tm (cube Ψ) A} → Part L t
unknown-part = part nowhere (λ Φ ρ f → nothing-from (not-inside f)) (λ Φ ρ f Φ' δ → nothing-equal (not-inside f))

module _ {Γᴹ : Conᴹ Γ} {P : Ty (Γ ▷ Empty) j} (Pᴷ : Tyᴷ (Γᴹ ▷ᴹ Emptyᶜ) j P) {u : Tm Γ Empty} (uᴹ : Tmᴹ Γᴹ Emptyᶜ u) where
  no-caseᶜ : Tmᴹ Γᴹ (raw Pᴷ [ one uᴹ refl ]ᶜ) (no-case P u refl)
  no-caseᶜ = tm (λ Ψ γ x → complete-at Pᴷ (the-variables (value uᴹ Ψ γ x)) (go (one uᴹ refl) x) (no-case P u refl [ γ ] refl) unknown-part)
    (λ Ψ γ x Φ ρ → complete-at-shift Pᴷ (the-variables (value uᴹ Ψ γ x)) (go (one uᴹ refl) x) (no-case P u refl [ γ ] refl) unknown-part Φ ρ)

-- The only computable element of the unit type
data Only (Ψ : Cube) : Tm (cube Ψ) Unit → Set where
  only : Only Ψ (unit refl)

only-shift : ∀ {Ψ u} → Only Ψ u → ∀ Φ (ρ : Φ ⇒ Ψ) → Only Φ (u [ ρ ] refl)
only-shift only Φ ρ = only

only-there : ∀ Ψ → Local Ψ zero Unit
only-there Ψ = local (λ Φ ρ → Only Φ) (λ Φ ρ u v → only-shift v) (λ { Φ ρ u only → refl }) (λ { Φ ρ u only Φ' ρ' Φ'' ρ'' → refl })

Unitᶜ : {Γᴹ : Conᴹ Γ} → Tyᴹ Γᴹ zero Unit
Unitᶜ = ty (λ Ψ _ _ → Partly (only-there Ψ)) (λ _ _ _ _ v → partly-shift v) (λ Ψ _ _ _ v → partly-id (only-there Ψ) v) (λ _ _ _ _ v → partly-∘ v)

unitᶜ : {Γᴹ : Conᴹ Γ} → Tmᴹ Γᴹ Unitᶜ (unit refl)
unitᶜ = tm (λ _ _ _ → known-value only) (λ _ _ _ _ _ → refl)

module _ {Γᴹ : Conᴹ Γ} {P : Ty (Γ ▷ Unit) j} (Pᴷ : Tyᴷ (Γᴹ ▷ᴹ Unitᶜ) j P) {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} (tᴹ : Tmᴹ Γᴹ (raw Pᴷ [ one unitᶜ refl ]ᶜ) t) where
  private
    Pᴹ = raw Pᴷ

  Result : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) u → Good (here (Unitᶜ {Γᴹ = Γᴹ}) x) u → Set (lev j)
  Result {Ψ} {γ} x u g = of Pᴹ Ψ (γ , u [ refl ]) (whole {Aᴹ = Unitᶜ} (x , g)) (one-case (P [ γ ↑ ]T) (t [ γ ] refl) u refl)

  result-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) u g → Result x u g → ∀ Φ (ρ : Φ ⇒ Ψ) → Result (x ∣ ρ) (u [ ρ ] refl) (g ∣ᵍ ρ)
  result-shift {Ψ} {γ} x u g = of-shift Pᴹ Ψ (γ , u [ refl ]) (whole {Aᴹ = Unitᶜ} (x , g)) _

  KnownResult : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) u → Good (only-there Ψ) u → Set (lev j)
  KnownResult {Ψ} x u g = Result x u (known-good (only-there Ψ) g)

  by-only : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (v : Only Ψ u) → KnownResult x u (spread (only-there Ψ) v)
  by-only {Ψ} {γ} x only = value tᴹ Ψ γ x

  result-along : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} {g h : Good (only-there Ψ) u} → g ≡ h → KnownResult x u g → KnownResult x u h
  result-along x {u} e v = carry₀ (λ h _ → KnownResult x u h) v e

  by-known : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (only-there Ψ) u) → KnownResult x u g
  by-known {Ψ} x g = result-along x (spread-val g) (by-only x (val g Ψ id))

  by-known-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (only-there Ψ) u) Φ (ρ : Φ ⇒ Ψ) → result-shift x u (known-good (only-there Ψ) g) (by-known x g) Φ ρ ≡ by-known (x ∣ ρ) (g ∣ᵍ ρ)
  by-known-shift {Ψ} {γ} x {u} g Φ ρ = moved (val g Ψ id) (spread-val g)
    where
    moved : ∀ {u} (v : Only Ψ u) {h : Good (only-there Ψ) u} (e : spread (only-there Ψ) v ≡ h) → result-shift x u (known-good (only-there Ψ) h) (result-along x e (by-only x v)) Φ ρ ≡ by-known (x ∣ ρ) (h ∣ᵍ ρ)
    moved only refl = value-shift tᴹ Ψ γ x Φ ρ

  module At {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) where
    module AtElement = Results (only-there Ψ) (λ Φ ρ → Result (x ∣ ρ)) (λ Φ ρ u g → result-shift (x ∣ ρ) u g)

    completing : AtElement.Completing
    completing = record
      { completed-from = λ v Φ ρ u g K m b → complete-at Pᴷ v (whole {Aᴹ = Unitᶜ} ((x ∣ ρ) , g)) _ (part K m b)
      ; completed-from-shift = λ v Φ ρ u g K m b → complete-at-shift Pᴷ v (whole {Aᴹ = Unitᶜ} ((x ∣ ρ) , g)) _ (part K m b)
      ; completed-from-reached = λ v Φ ρ u g K m b → complete-at-reached Pᴷ v (whole {Aᴹ = Unitᶜ} ((x ∣ ρ) , g)) _ (part K m b)
      }

    module Every = AtElement.From (λ Φ ρ u g → by-known (x ∣ ρ) g) (λ Φ ρ u g → by-known-shift (x ∣ ρ) g) completing
    module Onward = Later (only-there Ψ) (λ Φ ρ → Result (x ∣ ρ)) (λ Φ ρ u g → result-shift (x ∣ ρ) u g) (λ Φ ρ u g → by-known (x ∣ ρ) g) (λ Φ ρ u g → by-known-shift (x ∣ ρ) g) completing

  one-caseᶜ : {u : Tm Γ Unit} (uᴹ : Tmᴹ Γᴹ Unitᶜ u) → Tmᴹ Γᴹ (Pᴹ [ one uᴹ refl ]ᶜ) (one-case P t u refl)
  one-caseᶜ uᴹ = tm (λ Ψ γ x → At.Every.result-at x Ψ id (values uᴹ x))
    (λ Ψ γ x Φ ρ → trans (At.Every.result-at-shift x Ψ id (values uᴹ x) Φ ρ) (At.Onward.same-results x ρ Φ id (values uᴹ (x ∣ ρ))))

  one-caseᶜ-unit : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → value (one-caseᶜ unitᶜ) Ψ γ x ≡ value tᴹ Ψ γ x
  one-caseᶜ-unit Ψ γ x = At.Every.result-at-known x Ψ id (spread (only-there Ψ) only)

-- The result at an element of the unit type stays the same in a replaced context.
module _ {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {P : Ty (Γ ▷ Unit) j} (Pᴷ : Tyᴷ (Γᴹ ▷ᴹ Unitᶜ) j P) {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} (tᴹ : Tmᴹ Γᴹ (raw Pᴷ [ one unitᶜ refl ]ᶜ) t) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) where
  private
    Pᵈ = Pᴷ [ up (Unitᶜ {Γᴹ = Γᴹ}) σᴹ refl ]ᴷ
    tᵈ = pulled {Aᴹ = raw Pᴷ [ one unitᶜ refl ]ᶜ} tᴹ σᴹ

  by-only-moved : ∀ {Ψ} {γ : Sub (cube Ψ) Δ} (x : Elem Δᴹ Ψ γ) {u} (v : Only Ψ u) → by-only Pᴷ tᴹ (go σᴹ x) v ≡ by-only Pᵈ tᵈ x v
  by-only-moved x only = refl

  one-case-moved : {u : Tm Γ Unit} (uᴹ : Tmᴹ Γᴹ Unitᶜ u) → ∀ Ψ γ (x : Elem Δᴹ Ψ γ) → value (one-caseᶜ Pᴷ tᴹ uᴹ) Ψ (σ ∘ γ) (go σᴹ x) ≡ value (one-caseᶜ Pᵈ tᵈ (pulled {Aᴹ = Unitᶜ} uᴹ σᴹ)) Ψ γ x
  one-case-moved uᴹ Ψ γ x = same-known-results (only-there Ψ) _ _ (At.completing Pᴷ tᴹ (go σᴹ x))
    (λ Φ ρ u g → cong (result-along Pᴷ tᴹ (go σᴹ (x ∣ ρ)) (spread-val g)) (by-only-moved (x ∣ ρ) (val g Φ id))) Ψ id (values uᴹ (go σᴹ x))
