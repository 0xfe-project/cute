import Cubes.Decisions

module Valued.GluedOrigins (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Agreeing Variables
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions
open import Valued.GluedSides Variables decisions using (at-topᵛ; mapped; unglue-topᵛ)
open import Valued.Ways Variables decisions
open import Valued.GluedLine Variables decisions
open import Valued.GluedMove Variables decisions

-- The elements of the type on the face at the finish that are known before it is computed, together with their values
module Originsᵛ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) where
  module L = Glued-lineᵛ g r c t
  open L using (g₁; o; T; middleᵛ)

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) (f : faceᵛ g [ ⌊ σ ⌋ˢ ,I finish ]I ≡ finish) where
    top-there : Tyᵛ Δ i
    top-there = type-of (topᵛ g) [ _,Fᵛ_ {r = faceᵛ g} (σ ,Iᵛ finish) f ]ᵛᵀ

    opaque
      stayedᵛ : r [ ⌊ σ ⌋ˢ ]I ≡ finish → Tmᵛ Δ top-there
      stayedᵛ a = at-topᵛ (g [ σ ,Iᵛ finish ]ᴳᵛ) f (L.here σ a finish)

      movedᵛ : o [ ⌊ σ ⌋ˢ ]I ≡ finish → Tmᵛ Δ top-there
      movedᵛ b = L.top-way [ _,Fᵛ_ {r = o} σ b ,Iᵛ finish ]ᵛ refl

      stayedᵛ-is : (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → stayedᵛ a ≡ω at-topᵛ (g [ σ ,Iᵛ finish ]ᴳᵛ) f (L.here σ a finish)
      stayedᵛ-is a = refl

      movedᵛ-is : (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → movedᵛ b ≡ω L.top-way [ _,Fᵛ_ {r = o} σ b ,Iᵛ finish ]ᵛ refl
      movedᵛ-is b = refl
    stayed-imageᵛ : (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → mapped g (_,Fᵛ_ {r = faceᵛ g} (σ ,Iᵛ finish) f) (stayedᵛ a) ≡ω middleᵛ [ σ ]ᵛ refl
    stayed-imageᵛ a = transω (congω (mapped g (_,Fᵛ_ {r = faceᵛ g} (σ ,Iᵛ finish) f)) (stayedᵛ-is a)) (transω (unglue-topᵛ (g [ σ ,Iᵛ finish ]ᴳᵛ) f (L.here σ a finish))
      (transω (symω (L.still-line-at σ a finish)) (symω (L.middle-stillᵛ σ a))))
    moved-imageᵛ : (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → mapped g (_,Fᵛ_ {r = faceᵛ g} (σ ,Iᵛ finish) f) (movedᵛ b) ≡ω middleᵛ [ σ ]ᵛ refl
    moved-imageᵛ b = transω (congω (mapped g (_,Fᵛ_ {r = faceᵛ g} (σ ,Iᵛ finish) f)) (movedᵛ-is b)) (symω (L.middle-movedᵛ σ b))
    origins-agreeᵛ : (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → stayedᵛ a ≡ω movedᵛ b
    origins-agreeᵛ a b = transω (stayedᵛ-is a) (symω (transω (movedᵛ-is b) (forth-staysᵛ T (r [ pF ]I) L.T-unchanging L.top-start (_,Fᵛ_ {r = o} σ b ,Iᵛ finish) a (L.same-top σ a finish start f (everywhere-at (faceᵛ g) ⌊ σ ⌋ˢ b start)))))
  opaque
    unfolding stayedᵛ

    stayedᵛ[] : ∀ {Δ Θ} (σ : Subᵛ Δ Γ) (f : faceᵛ g [ ⌊ σ ⌋ˢ ,I finish ]I ≡ finish) (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (τ : Subᵛ Θ Δ) → stayedᵛ σ f a [ τ ]ᵛ refl ≡ω stayedᵛ (σ ∘ᵛ τ) (cong (_[ ⌊ τ ⌋ˢ ]I) f) (cong (_[ ⌊ τ ⌋ˢ ]I) a)
    stayedᵛ[] σ f a τ = refl

    movedᵛ[] : ∀ {Δ Θ} (σ : Subᵛ Δ Γ) (f : faceᵛ g [ ⌊ σ ⌋ˢ ,I finish ]I ≡ finish) (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) (τ : Subᵛ Θ Δ) → movedᵛ σ f b [ τ ]ᵛ refl ≡ω movedᵛ (σ ∘ᵛ τ) (cong (_[ ⌊ τ ⌋ˢ ]I) f) (cong (_[ ⌊ τ ⌋ˢ ]I) b)
    movedᵛ[] σ f b τ = refl
  first-place : Subᵛ (Γ ▷Fᵛ faceᵛ g₁ ▷Fᵛ r [ pF ]I) Γ
  first-place = pFᵛ {r = faceᵛ g₁} ∘ᵛ pFᵛ {r = r [ pF ]I}

  second-place : Subᵛ (Γ ▷Fᵛ faceᵛ g₁ ▷Fᵛ o [ pF ]I) Γ
  second-place = pFᵛ {r = faceᵛ g₁} ∘ᵛ pFᵛ {r = o [ pF ]I}

  stayed-onᵛ : On-further g₁ r
  stayed-onᵛ = stayedᵛ first-place (cong (_[ pF ]I) on-face) on-face

  moved-onᵛ : On-further g₁ o
  moved-onᵛ = movedᵛ second-place (cong (_[ pF ]I) on-face) on-face
  origins-fitᵛ : Fitᵛ g₁ middleᵛ r o stayed-onᵛ moved-onᵛ
  origins-fitᵛ = fitᵛ (stayed-imageᵛ first-place (cong (_[ pF ]I) on-face) on-face) (moved-imageᵛ second-place (cong (_[ pF ]I) on-face) on-face)
    (agreeingᵛ λ σ a b → transω (stayedᵛ[] first-place (cong (_[ pF ]I) on-face) on-face (furtherᵛ g₁ r σ a))
      (transω (origins-agreeᵛ (pFᵛ {r = faceᵛ g₁} ∘ᵛ σ) (cong (_[ ⌊ σ ⌋ˢ ]I) on-face) a b) (symω (movedᵛ[] second-place (cong (_[ pF ]I) on-face) on-face (furtherᵛ g₁ o σ b)))))
