open import Cubes.Decisions

module Valued.SmallRules (decisions : Decisions) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves
open import Valued.Joins
open import Valued.Cubes
open import Valued.Operations
open import Valued.Terms
open import Valued.Kept decisions
open import Valued.Computed decisions
open import Valued.OverCubes decisions
open import Syntax.Small
open import Syntax.SmallOperations
open import Syntax.NumberOperations
open import Cubes.Small
open import Cubes.KanReached using (tm-same)
open import Cubes.KanSmall decisions
open import Valued.Small
open import Valued.Numbers
open import Valued.JoinedSmall decisions
open import Valued.SmallTypes decisions
open import Valued.NumberType decisions

-- Nothing happens to elements of types that depend on nothing.
transp-Unitᵛ : (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵛ (Unitᴷ {Γᵛ ▷Iᵛ}) r) (t : Tmᵛ Γᵛ Unitᵛ) → transpᵛ Unitᴷ r c t refl ≡ω t
transp-Unitᵛ r c t = equal-over-cubes _ _ (transp-Unit r (syn-unchanging {A = Unitᴷ} {r} c) ⌊ t ⌋ᵗ refl) λ Ψ σ →
  transp-by (Unitᴷ {yoᵛ (Ψ +)}) unit-operations unit-moves Ψ id (r [ ⌊ σ ⌋ˢ ]I) (λ _ _ _ → record {}) (moved-types {A = Unitᴷ} {r} c σ) (t [ σ ]ᵛ refl)

transp-Emptyᵛ : (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵛ (Emptyᴷ {Γᵛ ▷Iᵛ}) r) (t : Tmᵛ Γᵛ Emptyᵛ) → transpᵛ Emptyᴷ r c t refl ≡ω t
transp-Emptyᵛ r c t = equal-over-cubes _ _ (transp-Empty r (syn-unchanging {A = Emptyᴷ} {r} c) ⌊ t ⌋ᵗ refl) λ Ψ σ →
  transp-by (Emptyᴷ {yoᵛ (Ψ +)}) empty-operations empty-moves Ψ id (r [ ⌊ σ ⌋ˢ ]I) (λ _ _ _ → record {}) (moved-types {A = Emptyᴷ} {r} c σ) (t [ σ ]ᵛ refl)

transp-ℕᵛ : (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵛ (ℕᴷ {Γᵛ ▷Iᵛ}) r) (t : Tmᵛ Γᵛ ℕᵛ) → transpᵛ ℕᴷ r c t refl ≡ω t
transp-ℕᵛ r c t = equal-over-cubes _ _ (transp-ℕ r (syn-unchanging {A = ℕᴷ} {r} c) ⌊ t ⌋ᵗ refl) λ Ψ σ →
  transp-by (ℕᴷ {yoᵛ (Ψ +)}) number-operations number-moves Ψ id (r [ ⌊ σ ⌋ˢ ]I) (λ _ _ _ → record {}) (moved-types {A = ℕᴷ} {r} c σ) (t [ σ ]ᵛ refl)

opaque
  unfolding joinᵁ

  unitᵛ : Tmᵛ Γᵛ Unitᵛ
  unitᵛ = both (unit refl) unitᶜ

  unit[]ᵛ : (σ : Subᵛ Δᵛ Γᵛ) → unitᵛ [ σ ]ᵛ refl ≡ω unitᵛ
  unit[]ᵛ σ = refl

  join-unit : ∀ {Γᵛ} {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (b : unitᵛ {Γᵛ} [ pFᵛ {r = r} ]ᵛ refl ≡ω unitᵛ [ sides-startᵛ {r = r} {s} c ]ᵛ refl) → joinᵁ {r = r} {s} c unitᵛ unitᵛ b ≡ω unitᵛ
  join-unit {Γᵛ} {r} {s} c b = whole-tm (tm-same {Aᴹ = Unitᶜ} (Whole-tm.val (joinᵁ {r = r} {s} c unitᵛ unitᵛ b)) (Whole-tm.val (unitᵛ {Γᵛ})) refl λ Ψ γ x → only-same {x = x} refl)

-- A composition of the only element of the unit type is that element.
comp-unitᵛ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (b : Starts (Unitᴷ {Γᵛ}) {r} {s} c unitᵛ unitᵛ) → compᵛ Unitᴷ {r} {s} c unitᵛ unitᵛ b refl ≡ω unitᵛ
comp-unitᵛ {r = r} {s} c b = transω (equal-over-cubes _ (joinᵁ {r = r} {s} c unitᵛ unitᵛ b) (sym (joinᵁ-syn {r = r} {s} c unitᵛ unitᵛ b (same-terms b))) λ Ψ σ →
  transω (comp-by (Unitᴷ {yoᵛ Ψ}) unit-operations unit-moves id {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (unitᵛ [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (unitᵛ [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b))
    (symω (joinᵁ-moved {r = r} {s} c unitᵛ unitᵛ b σ)))
  (join-unit {r = r} {s} c b)
