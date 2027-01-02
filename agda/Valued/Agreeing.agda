module Valued.Agreeing (Variables : Prop) where

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Valued.Contexts Variables
open import Valued.Faces Variables

-- Two elements given on faces, together with their values, are the same wherever both faces are reached.
record Agreeingᵛ {Γ : Conᵛ} {i : Nat} (A : Tyᵛ Γ i) (r o : Int ⌊ Γ ⌋) (u : Tmᵛ (Γ ▷Fᵛ r) (A [ pFᵛ {r = r} ]ᵛᵀ)) (v : Tmᵛ (Γ ▷Fᵛ o) (A [ pFᵛ {r = o} ]ᵛᵀ)) : Propω₁ where
  constructor agreeingᵛ
  field
    agreeᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → u [ _,Fᵛ_ {r = r} σ a ]ᵛ refl ≡ω v [ _,Fᵛ_ {r = o} σ b ]ᵛ refl
open Agreeingᵛ public

moved-agreeing : {A : Tyᵛ Γᵛ i} {r o : Int ⌊ Γᵛ ⌋} {u : Tmᵛ (Γᵛ ▷Fᵛ r) (A [ pFᵛ {r = r} ]ᵛᵀ)} {v : Tmᵛ (Γᵛ ▷Fᵛ o) (A [ pFᵛ {r = o} ]ᵛᵀ)} → Agreeingᵛ A r o u v → (σ : Subᵛ Δᵛ Γᵛ) →
  Agreeingᵛ (A [ σ ]ᵛᵀ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = r} σ ]ᵛ refl) (v [ _↑Fᵛ {r = o} σ ]ᵛ refl)
moved-agreeing w σ = agreeingᵛ λ τ a b → agreeᵛ w (σ ∘ᵛ τ) a b
