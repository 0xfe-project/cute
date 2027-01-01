module Cubes.MovesEqual where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base
open import Cubes.Kan

record Held (P : Prop) : Set where
  constructor held
  field proof : P
open Held

-- Functions on proofs are equal if they give the same at every proof.
at-proofs : ∀ {m} {P : Prop} {B : P → Set m} {f g : ∀ p → B p} → (∀ p → f p ≡ g p) → f ≡ g
at-proofs {P = P} {B} {f} {g} e = cong (λ (k : (h : Held P) → B (proof h)) p → k (held p)) (pointwise {f = λ h → f (proof h)} {λ h → g (proof h)} λ h → e (proof h))

-- Elements move in the same way if the types are built in the same way, the same lines stay the same, and carrying and composing give the same values.
module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} where
  moves-equal : (M N : Moves L) → (∀ Φ ρ → form M Φ ρ ≡ form N Φ ρ) → (∀ Φ ρ → still M Φ ρ ≡ still N Φ ρ) → (∀ Φ ρ r c h h' t tᴹ → move M Φ ρ r c h t tᴹ ≡ move N Φ ρ r c h' t tᴹ) →
    (∀ Φ ρ O → join M Φ ρ O ≡ join N Φ ρ O) → M ≡ N
  moves-equal M N a s m j = same M N (pointwise λ Φ → pointwise λ ρ → a Φ ρ) (pointwise λ Φ → pointwise λ ρ → s Φ ρ) m (pointwise λ Φ → pointwise λ ρ → pointwise λ O → j Φ ρ O)
    where
    same : (M N : Moves L) → form M ≡ form N → still M ≡ still N → (∀ Φ ρ r c h h' t tᴹ → move M Φ ρ r c h t tᴹ ≡ move N Φ ρ r c h' t tᴹ) → join M ≡ join N → M ≡ N
    same record { move = m ; join = j } record { move = n ; join = k } refl refl e refl
      with pointwise {f = m} {n} (λ Φ → pointwise λ ρ → pointwise λ r → at-proofs λ c → at-proofs λ h → pointwise λ t → pointwise λ tᴹ → e Φ ρ r c h h t tᴹ)
    ... | refl = refl
