module Terms.Agreeing where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces

-- Two elements given on faces are the same wherever both faces are reached.
record Agreeing {Γ : Con} {i : Nat} (A : Ty Γ i) (r o : Int Γ) (u : Tm (Γ ▷F r) (A [ pF ]T)) (v : Tm (Γ ▷F o) (A [ pF ]T)) : Prop where
  constructor agreeing
  field
    agree : ∀ {Δ} (σ : Sub Δ Γ) (a : r [ σ ]I ≡ finish) (b : o [ σ ]I ≡ finish) → u [ _,F_ {r = r} σ a ] refl ≡ v [ _,F_ {r = o} σ b ] refl
open Agreeing public
