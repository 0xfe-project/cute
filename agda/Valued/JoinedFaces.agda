import Cubes.Decisions

module Valued.JoinedFaces (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Agreeing
open import Terms.JoinedFaces
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Splits Variables decisions
open import Valued.Agreeing Variables

-- Two elements given on faces that agree where both are reached, joined on both faces, together with their values
module Joinedᵛ {Γ : Conᵛ} {i : Nat} (A : Tyᵛ Γ i) (r o : Int ⌊ Γ ⌋) (u : Tmᵛ (Γ ▷Fᵛ r) (A [ pFᵛ {r = r} ]ᵛᵀ)) (v : Tmᵛ (Γ ▷Fᵛ o) (A [ pFᵛ {r = o} ]ᵛᵀ)) (w : Agreeingᵛ A r o u v) where
  first-of : Tmᵛ (Γ ▷Fᵛ r ∪ o ▷Fᵛ r [ pF ]I) (A [ pFᵛ {r = r ∪ o} ∘ᵛ pFᵛ {r = r [ pF ]I} ]ᵛᵀ)
  first-of = u [ _,Fᵛ_ {r = r} (pFᵛ {r = r ∪ o} ∘ᵛ pFᵛ {r = r [ pF ]I}) on-face ]ᵛ refl

  second-of : Tmᵛ (Γ ▷Fᵛ r ∪ o ▷Fᵛ o [ pF ]I) (A [ pFᵛ {r = r ∪ o} ∘ᵛ pFᵛ {r = o [ pF ]I} ]ᵛᵀ)
  second-of = v [ _,Fᵛ_ {r = o} (pFᵛ {r = r ∪ o} ∘ᵛ pFᵛ {r = o [ pF ]I}) on-face ]ᵛ refl

  parts-agree : Agreeᵛ {A = A [ pFᵛ {r = r ∪ o} ]ᵛᵀ} {r [ pF ]I} {o [ pF ]I} first-of second-of
  parts-agree = agreeᵛ w (pFᵛ {r = r ∪ o} ∘ᵛ pFᵛ {r = r [ pF ]I} ∘ᵛ pFᵛ {r = o [ pF ∘ pF ]I}) (cong (_[ pF ]I) (on-face {r = r [ pF ]I})) (on-face {r = o [ pF ∘ pF ]I})

  opaque
    unfolding Joined.joined

    joinedᵛ : Tmᵛ (Γ ▷Fᵛ r ∪ o) (A [ pFᵛ {r = r ∪ o} ]ᵛᵀ)
    joinedᵛ = splitᵛ {A = A [ pFᵛ {r = r ∪ o} ]ᵛᵀ} {r = r [ pF ]I} {o [ pF ]I} on-face first-of second-of parts-agree refl

    joined-firstᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (h : r [ ⌊ σ ⌋ˢ ]I ∪ o [ ⌊ σ ⌋ˢ ]I ≡ finish) (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → joinedᵛ [ _,Fᵛ_ {r = r ∪ o} σ h ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = r} σ a ]ᵛ refl
    joined-firstᵛ σ h a = split-firstᵛ {A = A [ σ ]ᵛᵀ} {r = r [ ⌊ σ ⌋ˢ ]I} {o [ ⌊ σ ⌋ˢ ]I} {h} a

    joined-secondᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (h : r [ ⌊ σ ⌋ˢ ]I ∪ o [ ⌊ σ ⌋ˢ ]I ≡ finish) (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → joinedᵛ [ _,Fᵛ_ {r = r ∪ o} σ h ]ᵛ refl ≡ω v [ _,Fᵛ_ {r = o} σ b ]ᵛ refl
    joined-secondᵛ σ h b = split-secondᵛ {A = A [ σ ]ᵛᵀ} {r = r [ ⌊ σ ⌋ˢ ]I} {o [ ⌊ σ ⌋ˢ ]I} {h} b

    syn-joined : (w' : Agreeing ⌊ A ⌋ᵀ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ) → ⌊ joinedᵛ ⌋ᵗ ≡ Joined.joined {A = ⌊ A ⌋ᵀ} {r} {o} ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ w'
    syn-joined w' = refl

opaque
  unfolding Joinedᵛ.joinedᵛ

  joined-moved : {Γ Δ : Conᵛ} (A : Tyᵛ Γ i) (r o : Int ⌊ Γ ⌋) (u : Tmᵛ (Γ ▷Fᵛ r) (A [ pFᵛ {r = r} ]ᵛᵀ)) (v : Tmᵛ (Γ ▷Fᵛ o) (A [ pFᵛ {r = o} ]ᵛᵀ)) (w : Agreeingᵛ A r o u v) (σ : Subᵛ Δ Γ)
    (w' : Agreeingᵛ (A [ σ ]ᵛᵀ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = r} σ ]ᵛ refl) (v [ _↑Fᵛ {r = o} σ ]ᵛ refl)) →
    Joinedᵛ.joinedᵛ A r o u v w [ _↑Fᵛ {r = r ∪ o} σ ]ᵛ refl ≡ω Joinedᵛ.joinedᵛ (A [ σ ]ᵛᵀ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = r} σ ]ᵛ refl) (v [ _↑Fᵛ {r = o} σ ]ᵛ refl) w'
  joined-moved A r o u v w σ w' = refl
