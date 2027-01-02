module Cubes.MovesEqual (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Kan Variables
open import Cubes.Impossible Variables using (on-proofs)

-- Elements move in the same way if the types are built in the same way, the same lines stay the same, and carrying, composing and completing give the same values.
module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} where
  moves-equal : (M N : Moves L) → (∀ Φ ρ → form M Φ ρ ≡ form N Φ ρ) → (∀ Φ ρ → still M Φ ρ ≡ still N Φ ρ) → (∀ Φ ρ r c h h' t tᴹ → move M Φ ρ r c h t tᴹ ≡ move N Φ ρ r c h' t tᴹ) →
    (∀ Φ ρ O → join M Φ ρ O ≡ join N Φ ρ O) → (∀ v Φ ρ t P → complete M v Φ ρ t P ≡ complete N v Φ ρ t P) → M ≡ N
  moves-equal M N a s m j c = same M N (pointwise λ Φ → pointwise λ ρ → a Φ ρ) (pointwise λ Φ → pointwise λ ρ → s Φ ρ) m (pointwise λ Φ → pointwise λ ρ → pointwise λ O → j Φ ρ O)
    (on-proofs λ v → pointwise λ Φ → pointwise λ ρ → pointwise λ t → pointwise λ P → c v Φ ρ t P)
    where
    same : (M N : Moves L) → form M ≡ form N → still M ≡ still N → (∀ Φ ρ r c h h' t tᴹ → move M Φ ρ r c h t tᴹ ≡ move N Φ ρ r c h' t tᴹ) → join M ≡ join N → complete M ≡ complete N → M ≡ N
    same record { move = m ; join = j } record { move = n ; join = k } refl refl e refl refl
      with pointwise {f = m} {n} (λ Φ → pointwise λ ρ → pointwise λ r → on-proofs λ c → on-proofs λ h → pointwise λ t → pointwise λ tᴹ → e Φ ρ r c h h t tᴹ)
    ... | refl = refl
