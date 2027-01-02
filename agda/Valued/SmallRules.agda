import Cubes.Decisions

module Valued.SmallRules (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Small
open import Syntax.Numbers using (ℕ)
open import Syntax.Kan
open import Syntax.SmallOperations
open import Syntax.NumberOperations
open import Cubes.Base Variables
open import Cubes.Regions Variables using (true)
open import Cubes.Parts Variables using (renamed)
open import Cubes.Partial Variables using (known-value; is-known?; partial-completion)
open import Cubes.Corners Variables decisions using (true-on-face)
open import Cubes.Kan Variables using (side)
open import Cubes.KanJoin Variables using (problem)
open import Cubes.Joining Variables decisions
open import Cubes.NumberMoves Variables decisions using (number-moves)
open import Cubes.PartialJoins Variables decisions
open import Cubes.Small Variables
open import Cubes.SmallMoves Variables decisions
open import Cubes.Recursion Variables using (Numbers-over)
open import Valued.Contexts Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Terms Variables using (same-with-values)
open import Valued.Small Variables
open import Valued.Numbers Variables
open import Valued.SmallTypes Variables decisions
open import Valued.NumberType Variables decisions

-- A value seen in an equal term, and then in the first one again
there-and-back : ∀ {Γ Δ : Con} {A : Ty Γ i} (σ : Sub Δ Γ) (P : Tm Δ (A [ σ ]T) → Set (lev j)) {t u : Tm Γ A} (e : t ≡ u) (e' : u [ σ ] refl ≡ t [ σ ] refl) (x : P (u [ σ ] refl)) →
  carry₀ (λ v _ → P (v [ σ ] refl)) (carry₀ (λ v _ → P v) x e') e ≡ x
there-and-back σ P refl refl x = refl

opaque
  unfolding transpᵛ Unitᴷ Emptyᴷ ℕᴷ

  -- Nothing happens to elements of types that depend on nothing.
  transp-Unitᵛ : (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵛ (Unitᴷ {Γᵛ ▷Iᵛ}) r) (t : Tmᵛ Γᵛ Unitᵛ) → transpᵛ Unitᴷ r c t refl ≡ω t
  transp-Unitᵛ r c t = whole-tm (same-with-values {Aᴹ = Unitᶜ} _ _ (transp-Unit r (syn-unchanging {A = Unitᴷ} {r} c) (Whole-tm.syn t) refl)
    λ Ψ γ x → there-and-back {j = zero} {A = Unit} γ (holds (Units-over Ψ) Ψ id) {u = Whole-tm.syn t} (transp-Unit r (syn-unchanging {A = Unitᴷ} {r} c) (Whole-tm.syn t) refl) _ (value (Whole-tm.val t) Ψ γ x))

  transp-Emptyᵛ : (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵛ (Emptyᴷ {Γᵛ ▷Iᵛ}) r) (t : Tmᵛ Γᵛ Emptyᵛ) → transpᵛ Emptyᴷ r c t refl ≡ω t
  transp-Emptyᵛ r c t = whole-tm (same-with-values {Aᴹ = Emptyᶜ} _ _ (transp-Empty r (syn-unchanging {A = Emptyᴷ} {r} c) (Whole-tm.syn t) refl) λ Ψ γ x → never-equal _ _)

  transp-ℕᵛ : (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵛ (ℕᴷ {Γᵛ ▷Iᵛ}) r) (t : Tmᵛ Γᵛ ℕᵛ) → transpᵛ ℕᴷ r c t refl ≡ω t
  transp-ℕᵛ r c t = whole-tm (same-with-values {Aᴹ = Whole-ty.val ℕᵛ} _ _ (transp-ℕ r (syn-unchanging {A = ℕᴷ} {r} c) (Whole-tm.syn t) refl)
    λ Ψ γ x → there-and-back {j = zero} {A = ℕ} γ (holds (Numbers-over Ψ) Ψ id) {u = Whole-tm.syn t} (transp-ℕ r (syn-unchanging {A = ℕᴷ} {r} c) (Whole-tm.syn t) refl) _ (value (Whole-tm.val t) Ψ γ x))

unit-sides-known : ∀ {Ψ a g} (O : SidesOf (Units-over Ψ) a g) → (∀ Φ ρ f → is-known? (side (sides-at-face O) Φ ρ f) ≡ true) → units-known O ≡ true
unit-sides-known O = true-on-face (along-at O) λ Φ ρ f → is-known? (side (sides-at-face O) Φ ρ f)

renamed-self : ∀ {Ψ} {t : Tm (cube Ψ) Unit} (e : t ≡ t) (x : holds (Units-over Ψ) Ψ id t) → renamed (Units-over Ψ) {id} e x ≡ x
renamed-self refl x = refl

joined-unit : ∀ {Ψ} (O : SidesOf (Units-over Ψ) (unit refl) (the-unit Ψ)) (h : units-known O ≡ true) → UnitJoins.join-part Ψ (with-base O) ≡ FromUnit.unit-join O h
joined-unit {Ψ} O h = trans (UnitJoins.join-part-known Ψ only O) (joined-for-good (Units-over Ψ) (partial-completion (only-there Ψ)) (for-unit Ψ) Ψ id O h)

opaque
  unfolding compᵛ Unitᴷ

  unitᵛ : Tmᵛ Γᵛ Unitᵛ
  unitᵛ = both (unit refl) unitᶜ

  unit[]ᵛ : (σ : Subᵛ Δᵛ Γᵛ) → unitᵛ [ σ ]ᵛ refl ≡ω unitᵛ
  unit[]ᵛ σ = refl

  -- A composition of the only element of the unit type is that element.
  comp-unitᵛ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (b : Starts (Unitᴷ {Γᵛ}) {r} {s} c unitᵛ unitᵛ) → compᵛ Unitᴷ {r} {s} c unitᵛ unitᵛ b refl ≡ω unitᵛ
  comp-unitᵛ {Γᵛ} {r} {s} c b = whole-tm (same-with-values {Aᴹ = Unitᶜ} _ _ refl λ Ψ γ x →
    let O = its-sides (problem {Γᴹ = Whole-con.val Γᵛ} unit-type {r} {s} c {unit refl} {unit refl} unitᶜ unitᶜ (same-terms b) (tm-parts b) x)
        h = unit-sides-known O λ _ _ _ → refl in
    trans (joined-unit O h) (renamed-self (sym (FromUnit.unit-composed O h)) (known-value only)))
