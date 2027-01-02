import Cubes.Decisions

module Valued.CompletedPaths (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Paths
open import Terms.EndFaces
import Terms.CarriedPaths
open import Valued.Contexts Variables
open import Valued.Cubes Variables using (yoᵛ)
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.Paths Variables
open import Valued.Moves Variables
open import Valued.Ends Variables decisions
open import Valued.PathSides Variables decisions using (along-ends)
open import Valued.PathResults Variables decisions using (along-again)
open import Valued.PartialTerms Variables decisions
open import Valued.Completed Variables
open import Valued.Terms Variables using (equal-over-cubes)

-- A path that is known in a region is completed at every place. Its two ends are known as well.
module Complete-path (v : Variables) {Γ : Conᵛ} {i : Nat} (Q : Endsᵛ Γ i) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Pathsᵛ Q [ pRᵛ {K = K} ]ᵛᵀ)) where
  line : Kan (Γ ▷Iᵛ) i
  line = over Q

  K⁺ : Regionᵛ (Γ ▷Iᵛ)
  K⁺ = K [ pIᵛ ]ᴿ

  same-place : ∀ {Δ} (τ : Subᵛ Δ (Γ ▷Iᵛ)) → type-of line [ τ ]ᵛᵀ ≡ω type-of line [ (pIᵛ ∘ᵛ τ) ,Iᵛ (qI [ ⌊ τ ⌋ˢ ]I) ]ᵛᵀ
  same-place τ = congω (λ σ → type-of line [ σ ]ᵛᵀ) (symω (from-partsᵛ τ))

  points-known : Tmᵛ (Γ ▷Iᵛ ▷Rᵛ K⁺) (type-of line [ pRᵛ {K = K⁺} ]ᵛᵀ)
  points-known = at (Q [ pIᵛ ∘ᵛ pRᵛ {K = K⁺} ]ₑᵛ) (u [ _↑Rᵛ {K = K} pIᵛ ]ᵛ refl) qI [ idᵛ ]ᵛ same-place (pRᵛ {K = K⁺})

  points : Tm (⌊ Γ ⌋ ▷I) ⌊ type-of line ⌋ᵀ
  points = ⌊ points-known ⌋ᵗ

  ending : Int (⌊ Γ ⌋ ▷I)
  ending = at-ends qI

  ends-known : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ ending) (type-of line [ pFᵛ {r = ending} ]ᵛᵀ)
  ends-known = ends (Q [ pIᵛ ∘ᵛ pFᵛ {r = ending} ]ₑᵛ) (qI [ pF ]I) on-face [ idᵛ ]ᵛ same-place (pFᵛ {r = ending})

  ends-seen : ⌊ ends-known ⌋ᵗ ≡ points [ pF ] refl
  ends-seen = cong (λ w → w [ id ] same-types (same-place (pFᵛ {r = ending}))) (trans (syn-ends (Q [ pIᵛ ∘ᵛ pFᵛ {r = ending} ]ₑᵛ) (qI [ pF ]I) on-face)
    (sym (Terms.CarriedPaths.same-ends (plain-ends Q Terms.CarriedPaths.[ pI ∘ pF {r = ending} ]ₑ) (⌊ u ⌋ᵗ [ pI ∘ pF {r = ending} ] refl) (qI [ pF ]I) on-face)))

  module E = On-face (type-of line) ending points ends-known ends-seen

  both-agree : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) (Γ ▷Iᵛ)) (a : Everywhere (K⁺ [ σ ]ᴿ)) (b : Everywhere (faceᴿ ending [ σ ]ᴿ)) → points-known [ _,Rᵛ_ {K = K⁺} σ a ]ᵛ refl ≡ω E.on-region [ _,Rᵛ_ {K = faceᴿ ending} σ b ]ᵛ refl
  both-agree Ψ σ a b = transω (congω (λ w → w [ idᵛ ]ᵛ same-place σ) (transω (same-ends (Q [ pIᵛ ∘ᵛ σ ]ₑᵛ) (u [ _,Rᵛ_ {K = K} (pIᵛ ∘ᵛ σ) a ]ᵛ refl) (qI [ ⌊ σ ⌋ˢ ]I) (face-reached b))
      (symω (ends[] (Q [ pIᵛ ∘ᵛ pFᵛ {r = ending} ]ₑᵛ) (qI [ pF ]I) on-face (_,Fᵛ_ {r = ending} σ (face-reached b))))))
    (symω (E.on-region-at σ b))

  module Known = Both (type-of line) K⁺ (faceᴿ ending) points-known E.on-region E.syn-on-region both-agree

  known : Regionᵛ (Γ ▷Iᵛ)
  known = K⁺ ∪ᴿ faceᴿ ending

  opaque
    completed-line : Tmᵛ (Γ ▷Iᵛ) (type-of (over Q))
    completed-line = completeᵛ v line known Known.both-terms refl

    syn-completed-line : ⌊ completed-line ⌋ᵗ ≡ points
    syn-completed-line = Known.syn-both

    line-at : ∀ {Δ} (τ : Subᵛ Δ (Γ ▷Iᵛ)) (k : Everywhere (known [ τ ]ᴿ)) → completed-line [ τ ]ᵛ refl ≡ω Known.both-terms [ _,Rᵛ_ {K = known} τ k ]ᵛ refl
    line-at τ k = completed-at {v = v} {line} {known} {Known.both-terms} τ k

  ends-known-at : ∀ {Δ} (τ : Subᵛ Δ (Γ ▷Iᵛ)) (h : ending [ ⌊ τ ⌋ˢ ]I ≡ finish) → E.on-region [ _,Rᵛ_ {K = faceᴿ ending} τ (face-everywhere h) ]ᵛ refl ≡ω ends-known [ _,Fᵛ_ {r = ending} τ h ]ᵛ refl
  ends-known-at τ h = equal-over-cubes _ _ (trans (cong (_[ ⌊ τ ⌋ˢ ] refl) E.syn-on-region) (sym (cong (_[ _,F_ {r = ending} ⌊ τ ⌋ˢ h ] refl) ends-seen)))
    λ Ψ σ → E.on-region-at (τ ∘ᵛ σ) (everywhere-at {K = faceᴿ (ending [ ⌊ τ ⌋ˢ ]I)} (face-everywhere h) σ)

  at-end : (k : Int ⌊ Γ ⌋) (h : at-ends k ≡ finish) → completed-line [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends Q k h
  at-end k h = transω (line-at ⟨ k ⟩Iᵛ there) (transω (Known.both-second ⟨ k ⟩Iᵛ there (face-everywhere h)) (transω (ends-known-at ⟨ k ⟩Iᵛ h)
    (ends[] (Q [ pIᵛ ∘ᵛ pFᵛ {r = ending} ]ₑᵛ) (qI [ pF ]I) on-face (_,Fᵛ_ {r = ending} ⟨ k ⟩Iᵛ h))))
    where
    there : Everywhere (known [ ⟨ k ⟩Iᵛ ]ᴿ)
    there = everywhere-second {K = K⁺ [ ⟨ k ⟩Iᵛ ]ᴿ} {faceᴿ (at-ends k)} (face-everywhere h)

  opaque
    complete-path : Tmᵛ Γ (Pathsᵛ Q)
    complete-path = along-ends Q completed-line at-end

    complete-path-reached : (f : Everywhere K) → complete-path ≡ω u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl
    complete-path-reached f = along-again Q (u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl) at-end (transω (line-at idᵛ everywhere-known) (Known.both-first idᵛ everywhere-known there))
      where
      there : Everywhere K⁺
      there = everywhere-at {K = K} f pIᵛ
      everywhere-known : Everywhere known
      everywhere-known = everywhere-first {K = K⁺} {faceᴿ ending} there

plain-again : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {t : Tm Γ (Path A x y)} {w : Tm (Γ ▷I) A} {a : w [ ⟨ start ⟩I ] refl ≡ x} {b : w [ ⟨ finish ⟩I ] refl ≡ y} →
  w ≡ point {A = A [ pI ↑I ]T} {x [ pI ] refl} {y [ pI ] refl} (t [ pI ] refl) refl qI refl → along {A = A} {x} {y} w a b refl ≡ t
plain-again refl = Pathη

module _ (v : Variables) {Γ : Conᵛ} {i : Nat} (Q : Endsᵛ Γ i) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Pathsᵛ Q [ pRᵛ {K = K} ]ᵛᵀ)) where
  module Here = Complete-path v Q K u

  opaque
    unfolding Complete-path.complete-path

    complete-path-syn : ⌊ Here.complete-path ⌋ᵗ ≡ ⌊ u ⌋ᵗ
    complete-path-syn = plain-again {A = ⌊ type-of (over Q) ⌋ᵀ} {⌊ left Q ⌋ᵗ} {⌊ right Q ⌋ᵗ} {⌊ u ⌋ᵗ} Here.syn-completed-line

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) where
    module After = Complete-path v (Q [ σ ]ₑᵛ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl)

    ends-moved : Here.ends-known [ _↑Fᵛ {r = Here.ending} (σ ↑Iᵛ) ]ᵛ refl ≡ω After.ends-known
    ends-moved = congω (λ w → w [ idᵛ ]ᵛ After.same-place (pFᵛ {r = After.ending})) (ends[] (Q [ pIᵛ ∘ᵛ pFᵛ {r = Here.ending} ]ₑᵛ) (qI [ pF ]I) on-face (_↑Fᵛ {r = Here.ending} (σ ↑Iᵛ)))

    known-moved : Here.Known.both-terms [ _↑Rᵛ {K = Here.known} (σ ↑Iᵛ) ]ᵛ refl ≡ω After.Known.both-terms
    known-moved = Both-moved.both-moved (type-of (over Q)) Here.K⁺ (faceᴿ Here.ending) Here.points-known Here.E.on-region Here.E.syn-on-region Here.both-agree (σ ↑Iᵛ) After.E.on-region After.E.syn-on-region After.both-agree
      (On-face-moved.on-region-moved (type-of (over Q)) Here.ending Here.points Here.ends-known Here.ends-seen (σ ↑Iᵛ) After.ends-known After.ends-seen ends-moved)

    opaque
      unfolding Complete-path.completed-line

      line-moved : Here.completed-line [ σ ↑Iᵛ ]ᵛ refl ≡ω After.completed-line
      line-moved = same-completed {v = v} {After.line} {After.known} {d = refl} known-moved

    opaque
      unfolding Complete-path.complete-path

      complete-path-moved : Here.complete-path [ σ ]ᵛ refl ≡ω After.complete-path
      complete-path-moved = along-moved Here.completed-line Here.at-end line-moved After.at-end
        where
        along-moved : (w : Tmᵛ (Γ ▷Iᵛ) (type-of (over Q))) (a : (k : Int ⌊ Γ ⌋) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends Q k h) {w' : Tmᵛ (Δ ▷Iᵛ) (type-of (over (Q [ σ ]ₑᵛ)))} → w [ σ ↑Iᵛ ]ᵛ refl ≡ω w' →
          (a' : (k : Int ⌊ Δ ⌋) (h : at-ends k ≡ finish) → w' [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends (Q [ σ ]ₑᵛ) k h) → along-ends Q w a [ σ ]ᵛ refl ≡ω along-ends (Q [ σ ]ₑᵛ) w' a'
        along-moved w a refl a' = refl
