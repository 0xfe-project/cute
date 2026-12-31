module Cubes.Small where

open import Equality
open import Syntax.Contexts
open import Syntax.Small
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Small sorts substitutions contexts

-- No element of the empty type is computable.
data Never : Set where

Emptyᶜ : {Γᴹ : Conᴹ Γ} → Tyᴹ Γᴹ zero Empty
Emptyᶜ = ty (λ _ _ _ _ → Never) (λ _ _ _ _ ()) (λ _ _ _ _ ()) (λ _ _ _ _ ())

never : ∀ {ℓ} {S : Set ℓ} → Never → S
never ()

never-equal : ∀ {ℓ} {S : Set ℓ} {a b : S} → Never → a ≡ b
never-equal ()

module _ {Γᴹ : Conᴹ Γ} {P : Ty (Γ ▷ Empty) j} (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Emptyᶜ) j P) {u : Tm Γ Empty} (uᴹ : Tmᴹ Γᴹ Emptyᶜ u) where
  no-caseᶜ : Tmᴹ Γᴹ (Pᴹ [ one uᴹ refl ]ᶜ) (no-case P u refl)
  no-caseᶜ = tm (λ Ψ γ x → never (value uᴹ Ψ γ x)) (λ Ψ γ x Φ ρ → never-equal (value uᴹ Ψ γ x))

-- The only computable element of the unit type
data Only (Ψ : Cube) : Tm (cube Ψ) Unit → Set where
  only : Only Ψ (unit refl)

only-shift : ∀ {Ψ u} → Only Ψ u → ∀ Φ (ρ : Φ ⇒ Ψ) → Only Φ (u [ ρ ] refl)
only-shift only Φ ρ = only

Unitᶜ : {Γᴹ : Conᴹ Γ} → Tyᴹ Γᴹ zero Unit
Unitᶜ = ty (λ Ψ _ _ → Only Ψ) (λ _ _ _ _ → only-shift) (λ { _ _ _ _ only → refl }) (λ { _ _ _ _ only _ _ _ _ → refl })

unitᶜ : {Γᴹ : Conᴹ Γ} → Tmᴹ Γᴹ Unitᶜ (unit refl)
unitᶜ = tm (λ _ _ _ → only) (λ _ _ _ _ _ → refl)

module _ {Γᴹ : Conᴹ Γ} {P : Ty (Γ ▷ Unit) j} (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Unitᶜ) j P) {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} (tᴹ : Tmᴹ Γᴹ (Pᴹ [ one unitᶜ refl ]ᶜ) t) where
  Result : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) u → Good (here (Unitᶜ {Γᴹ = Γᴹ}) x) u → Set (lev j)
  Result {Ψ} {γ} x u g = of Pᴹ Ψ (γ , u [ refl ]) (whole {Aᴹ = Unitᶜ} (x , g)) (one-case (P [ γ ↑ ]T) (t [ γ ] refl) u refl)

  by-only : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (v : Only Ψ u) → Result x u (spread (here (Unitᶜ {Γᴹ = Γᴹ}) x) v)
  by-only {Ψ} {γ} x only = value tᴹ Ψ γ x

  result-along : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} {g h : Good (here (Unitᶜ {Γᴹ = Γᴹ}) x) u} → g ≡ h → Result x u g → Result x u h
  result-along x {u} e v = carry₀ (λ h _ → Result x u h) v e

  by-element : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (here (Unitᶜ {Γᴹ = Γᴹ}) x) u) → Result x u g
  by-element {Ψ} x g = result-along x (spread-val g) (by-only x (val g Ψ id))

  by-element-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (here (Unitᶜ {Γᴹ = Γᴹ}) x) u) Φ (ρ : Φ ⇒ Ψ) →
    of-shift Pᴹ Ψ (γ , u [ refl ]) (whole {Aᴹ = Unitᶜ} (x , g)) (one-case (P [ γ ↑ ]T) (t [ γ ] refl) u refl) (by-element x g) Φ ρ ≡ by-element (x ∣ ρ) (g ∣ᵍ ρ)
  by-element-shift {Ψ} {γ} x {u} g Φ ρ = moved (val g Ψ id) (spread-val g)
    where
    moved : ∀ {u} (v : Only Ψ u) {h : Good (here (Unitᶜ {Γᴹ = Γᴹ}) x) u} (e : spread (here (Unitᶜ {Γᴹ = Γᴹ}) x) v ≡ h) →
      of-shift Pᴹ Ψ (γ , u [ refl ]) (whole {Aᴹ = Unitᶜ} (x , h)) (one-case (P [ γ ↑ ]T) (t [ γ ] refl) u refl) (result-along x e (by-only x v)) Φ ρ ≡ by-element (x ∣ ρ) (h ∣ᵍ ρ)
    moved only refl = value-shift tᴹ Ψ γ x Φ ρ

  one-caseᶜ : {u : Tm Γ Unit} (uᴹ : Tmᴹ Γᴹ Unitᶜ u) → Tmᴹ Γᴹ (Pᴹ [ one uᴹ refl ]ᶜ) (one-case P t u refl)
  one-caseᶜ uᴹ = tm (λ Ψ γ x → by-element x (values uᴹ x)) (λ Ψ γ x Φ ρ → by-element-shift x (values uᴹ x) Φ ρ)

-- The result at an element of the unit type stays the same in a replaced context.
one-case-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {P : Ty (Γ ▷ Unit) j} (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Unitᶜ) j P) {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} (tᴹ : Tmᴹ Γᴹ (Pᴹ [ one unitᶜ refl ]ᶜ) t) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) →
  ∀ {Ψ} {γ : Sub (cube Ψ) Δ} (x : Elem Δᴹ Ψ γ) {u} (v : Only Ψ u) {g : Good (here (Unitᶜ {Γᴹ = Γᴹ}) (go σᴹ x)) u} (e : spread (here (Unitᶜ {Γᴹ = Γᴹ}) (go σᴹ x)) v ≡ g) →
  result-along Pᴹ tᴹ (go σᴹ x) e (by-only Pᴹ tᴹ (go σᴹ x) v) ≡
    result-along (Pᴹ [ up (Unitᶜ {Γᴹ = Γᴹ}) σᴹ refl ]ᶜ) (pulled {Aᴹ = Pᴹ [ one unitᶜ refl ]ᶜ} tᴹ σᴹ) x e (by-only (Pᴹ [ up (Unitᶜ {Γᴹ = Γᴹ}) σᴹ refl ]ᶜ) (pulled {Aᴹ = Pᴹ [ one unitᶜ refl ]ᶜ} tᴹ σᴹ) x v)
one-case-moved Pᴹ tᴹ σᴹ x only refl = refl

small : Small
small = record
  { Emptyᴹ = Emptyᶜ
  ; Empty[]ᴹ = refl
  ; no-caseᴹ = λ Pᴹ uᴹ h d → retype {Aᴹ = Pᴹ [ one uᴹ refl ]ᶜ} d (no-caseᶜ Pᴹ uᴹ)
  ; no-case[]ᴹ = λ { h refl refl a f k h' d' → refl }
  ; Unitᴹ = Unitᶜ
  ; Unit[]ᴹ = refl
  ; unitᴹ = λ e → retype {Aᴹ = Unitᶜ} e unitᶜ
  ; unit[]ᴹ = λ { refl refl e'' → refl }
  ; one-caseᴹ = λ Pᴹ h tᴹ uᴹ d → retype {Aᴹ = Pᴹ [ one uᴹ refl ]ᶜ} d (one-caseᶜ Pᴹ tᴹ uᴹ)
  ; one-case[]ᴹ = λ { {σᴹ = σᴹ} {Pᴹ} h {tᴹ} {uᴹ} refl refl a f k h' v d' → tm-equal _ _ λ Ψ γ x → one-case-moved Pᴹ tᴹ σᴹ x (value uᴹ Ψ _ (go σᴹ x)) (spread-val (values uᴹ (go σᴹ x))) }
  ; one-case-unitᴹ = λ { h e refl d' → refl }
  }
