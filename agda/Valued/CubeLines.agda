module Valued.CubeLines (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Cubes.Base Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Cubes Variables

-- The identity of a cube with one more place
opaque
  unfolding onᵛ

  on-id-line : onᵛ {yoᵛ (Φ +)} {Φ +} id ≡ω idᵛ
  on-id-line = refl
{-# REWRITE on-id-line #-}

opaque
  unfolding onᵛ

  -- A substitution into a cube is given by its places alone.
  on-places : {Γᵛ : Conᵛ} {Ψ : Cube} (σ : Subᵛ Γᵛ (yoᵛ Ψ)) → σ ≡ω onᵛ {Γᵛ} {Ψ} ⌊ σ ⌋ˢ
  on-places σ = refl

-- The same on a face
on-face-places : {Γᵛ : Conᵛ} {Ψ : Cube} {o : Int (cube Ψ)} (σ : Subᵛ Γᵛ (yoᵛ Ψ ▷Fᵛ o)) (w : o [ pF {r = o} ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → σ ≡ω _,Fᵛ_ {r = o} (onᵛ {Γᵛ} {Ψ} (pF {r = o} ∘ ⌊ σ ⌋ˢ)) w
on-face-places {Γᵛ} {Ψ} {o} σ w = with-first {pFᵛ {r = o} ∘ᵛ σ} {onᵛ {Γᵛ} {Ψ} (pF {r = o} ∘ ⌊ σ ⌋ˢ)} (on-places {Γᵛ} {Ψ} (pFᵛ {r = o} ∘ᵛ σ)) {cong (_[ ⌊ σ ⌋ˢ ]I) on-face} w
  where
  with-first : ∀ {τ τ' : Subᵛ Γᵛ (yoᵛ Ψ)} → τ ≡ω τ' → {w : o [ ⌊ τ ⌋ˢ ]I ≡ finish} (w' : o [ ⌊ τ' ⌋ˢ ]I ≡ finish) → _,Fᵛ_ {r = o} τ w ≡ω _,Fᵛ_ {r = o} τ' w'
  with-first refl w' = refl
