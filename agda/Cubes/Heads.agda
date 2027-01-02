import Cubes.Decisions

module Cubes.Heads (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Decisions Variables
open Decisions decisions
open import Cubes.Impossible Variables
open import Cubes.Regions Variables
open import Cubes.Parts Variables using (renamed)
open import Cubes.Corners Variables decisions
open import Cubes.Kan Variables
open import Cubes.Joining Variables decisions

-- A term over a cube together with its value
record Worth {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) : Set (lev i) where
  constructor worth
  field
    term : Tm (cube Ψ) A
    its-value : holds L Ψ id term
open Worth public

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} where
  at-place : Worth L → ∀ {Φ} (δ : Φ ⇒ Ψ) → Worth (L ∥ δ)
  at-place (worth t x) δ = worth (t [ δ ] refl) (shift L _ _ t x _ δ)

  same-worth : {t u : Tm (cube Ψ) A} (e : t ≡ u) {x : holds L Ψ id t} {y : holds L Ψ id u} → renamed L {id} e x ≡ y → _≡_ {A = Worth L} (worth t x) (worth u y)
  same-worth refl refl = refl

  from-worth : {t u : Tm (cube Ψ) A} {x : holds L Ψ id t} {y : holds L Ψ id u} → _≡_ {A = Worth L} (worth t x) (worth u y) → (e : t ≡ u) → renamed L {id} e x ≡ y
  from-worth refl e = refl

-- The sides on lines: what reaches the face of the sides at some place reaches it on the whole line.
module Lines {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {a : Tm (cube Ψ) A} {g : Good L a} (O : SidesOf L a g) where
  on-line : ∀ {Φ} (γ : Φ ⇒ Ψ) → reached-at O [ γ ]I ≡ finish → ∀ k → along-at O [ γ ,I k ]I ≡ finish
  on-line γ f k = trans (cong (_[ γ ,I k ]I) (stays-at O)) f

  reached-below : ∀ {Φ} (ρ : Φ ⇒ Ψ +) → along-at O [ ρ ]I ≡ finish → reached-at O [ pI ∘ ρ ]I ≡ finish
  reached-below ρ f = trans (sym (cong (_[ ρ ]I) (stays-at O))) f

  side-worth : ∀ Φ (ρ : Φ ⇒ Ψ +) (f : along-at O [ ρ ]I ≡ finish) → Worth (L ∥ (pI ∘ ρ))
  side-worth Φ ρ f = worth (term-at O [ ρ ,F f ] refl) (side (sides-at-face O) Φ ρ f)

  base-worth : ∀ Φ (γ : Φ ⇒ Ψ) → Worth (L ∥ γ)
  base-worth Φ γ = worth (a [ γ ] refl) (val g Φ γ)

  -- The side on the line over a replacement that reaches the face
  line-worth : ∀ Φ (γ : Φ ⇒ Ψ) → reached-at O [ γ ]I ≡ finish → Worth (L ∥ (γ ∘ pI {Γ = cube Φ}))
  line-worth Φ γ f = side-worth (Φ +) (γ ↑I) (on-line (γ ∘ pI) (cong (_[ pI ]I) f) qI)

  at-line : ∀ Φ (γ : Φ ⇒ Ψ) f k → at-place {L = L ∥ (γ ∘ pI {Γ = cube Φ})} (line-worth Φ γ f) ⟨ k ⟩I ≡ side-worth Φ (γ ,I k) (on-line γ f k)
  at-line Φ γ f k = same-worth {L = L ∥ γ} refl (side-shift (sides-at-face O) (Φ +) (γ ↑I) _ Φ ⟨ k ⟩I)

  line-starts : ∀ Φ (γ : Φ ⇒ Ψ) f → at-place {L = L ∥ (γ ∘ pI {Γ = cube Φ})} (line-worth Φ γ f) ⟨ start ⟩I ≡ base-worth Φ γ
  line-starts Φ γ f = trans (at-line Φ γ f start) (sym (same-worth {L = L ∥ γ} (cong (λ v → v [ γ ,F f ] refl) (agrees-at O)) (meets-at O Φ γ f)))

  side-on-line : ∀ Φ (ρ : Φ ⇒ Ψ +) f → at-place {L = L ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} (line-worth Φ (pI ∘ ρ) (reached-below ρ f)) ⟨ qI [ ρ ]I ⟩I ≡ side-worth Φ ρ f
  side-on-line Φ ρ f = at-line Φ (pI ∘ ρ) (reached-below ρ f) (qI [ ρ ]I)

-- Whether the values of all sides are known to begin in some way
module Heads {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) (head? : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t} → holds L Φ ρ t → Bool)
  (head-stays : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t} (x : holds L Φ ρ t) → head? x ≡ true → ∀ Φ' (δ : Φ' ⇒ Φ) → head? (shift L Φ ρ t x Φ' δ) ≡ true)
  (no-head : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t} (x : holds L Φ ρ t) → (head? x ≡ true → ⊥ᵖ) → Variables) where

  module _ {Φ : Cube} {ρ : Φ ⇒ Ψ} {a : Tm (cube Φ) (A [ ρ ]T)} {g : Good (L ∥ ρ) a} (O : SidesOf (L ∥ ρ) a g) where
    side-head : ∀ Φ' (δ : Φ' ⇒ Φ +) → along-at O [ δ ]I ≡ finish → Bool
    side-head Φ' δ f = head? (side (sides-at-face O) Φ' δ f)

    all-heads : Bool
    all-heads = on-whole-face (along-at O) side-head

    side-head-stays : ∀ Φ' (δ : Φ' ⇒ Φ +) f → side-head Φ' δ f ≡ true → ∀ Φ'' (ε : Φ'' ⇒ Φ') → side-head Φ'' (δ ∘ ε) (cong (_[ ε ]I) f) ≡ true
    side-head-stays Φ' δ f e Φ'' ε = trans (sym (cong head? (side-shift (sides-at-face O) Φ' δ f Φ'' ε))) (head-stays (side (sides-at-face O) Φ' δ f) e Φ'' ε)

    each-head : all-heads ≡ true → ∀ Φ' (δ : Φ' ⇒ Φ +) f → side-head Φ' δ f ≡ true
    each-head = true-of-face (along-at O) side-head side-head-stays

    some-head-missing : (all-heads ≡ true → ⊥ᵖ) → Variables
    some-head-missing = not-on-face (along-at O) side-head λ Φ' δ f → no-head (side (sides-at-face O) Φ' δ f)

  all-heads-stay : ∀ {Φ} {ρ : Φ ⇒ Ψ} {a} {g : Good (L ∥ ρ) a} (O : SidesOf (L ∥ ρ) a g) → all-heads O ≡ true → ∀ {Φ'} (δ : Φ' ⇒ Φ) → all-heads {ρ = ρ ∘ δ} (O ∣ˢ δ) ≡ true
  all-heads-stay {ρ = ρ} O h δ = true-on-face (along-at O [ δ ↑I ]I) (side-head {ρ = ρ ∘ δ} (O ∣ˢ δ)) λ Φ' ε f → each-head O h Φ' ((δ ↑I) ∘ ε) f
