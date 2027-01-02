module Terms.JoinedFaces where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Agreeing

-- Two elements given on faces that agree where both are reached, joined on both faces
module Joined {Γ : Con} {A : Ty Γ i} {r o : Int Γ} (u : Tm (Γ ▷F r) (A [ pF ]T)) (v : Tm (Γ ▷F o) (A [ pF ]T))
    (w : Agreeing A r o u v) where
  opaque
    joined : Tm (Γ ▷F r ∪ o) (A [ pF ]T)
    joined = split {A = A [ pF ]T} {r [ pF ]I} {o [ pF ]I} on-face (u [ _,F_ {r = r} (pF ∘ pF) on-face ] refl) (v [ _,F_ {r = o} (pF ∘ pF) on-face ] refl) (agree w (pF ∘ pF ∘ pF) (cong (_[ pF ]I) on-face) on-face) refl

    joined-first : ∀ {Δ} (σ : Sub Δ Γ) (h : r [ σ ]I ∪ o [ σ ]I ≡ finish) (a : r [ σ ]I ≡ finish) → joined [ _,F_ {r = r ∪ o} σ h ] refl ≡ u [ _,F_ {r = r} σ a ] refl
    joined-first σ h a = split-first {A = A [ σ ]T} {r = r [ σ ]I} {o [ σ ]I} {h} a

    joined-second : ∀ {Δ} (σ : Sub Δ Γ) (h : r [ σ ]I ∪ o [ σ ]I ≡ finish) (b : o [ σ ]I ≡ finish) → joined [ _,F_ {r = r ∪ o} σ h ] refl ≡ v [ _,F_ {r = o} σ b ] refl
    joined-second σ h b = split-second {A = A [ σ ]T} {r = r [ σ ]I} {o [ σ ]I} {h} b
