module Valued.Completed (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Faces Variables using (same-term)
open import Cubes.Regions Variables using (Regionᶜ; region; inside; inside-stays; withinᶜ; leaveᶜ; into-region)
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.KanReached Variables using (tm-same)
open import Valued.Contexts Variables
open import Valued.Regions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)

-- A term whose value is known in a region, in any context
module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) (K : Regionᶜ Γᴹ) {t : Tm Γ A} (uᴹ : Tmᴹ (withinᶜ Γᴹ K) (raw Aᴷ [ leaveᶜ {K = K} ]ᶜ) t) where

  known-over : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → Part (here (raw Aᴷ) x) (t [ γ ] refl)
  known-over {Ψ} {γ} x = part (region (λ Φ ρ → inside K Φ (γ ∘ ρ) (x ∣ ρ)) (λ Φ ρ → inside-stays K Φ (γ ∘ ρ) (x ∣ ρ)))
    (λ Φ ρ f → value uᴹ Φ (γ ∘ ρ) (into-region {K = K} (x ∣ ρ) f)) (λ Φ ρ f Φ' ρ' → value-shift uᴹ Φ (γ ∘ ρ) (into-region {K = K} (x ∣ ρ) f) Φ' ρ')

  completeᶜ : Variables → Tmᴹ Γᴹ (raw Aᴷ) t
  value (completeᶜ v) Ψ γ x = complete (moves Aᴷ Ψ γ x) v Ψ id (t [ γ ] refl) (known-over x)
  value-shift (completeᶜ v) Ψ γ x Φ ρ = trans (complete-shift (moves Aᴷ Ψ γ x) v Ψ id (t [ γ ] refl) (known-over x) Φ ρ) (same-complete (moves-shift Aᴷ Ψ γ x Φ ρ) v Φ id (t [ γ ∘ ρ ] refl) (known-over (x ∣ ρ)))

opaque
  unfolding transpᵛ pRᵛ

  completeᵛ : Variables → (A : Kan Γᵛ i) (K : Regionᵛ Γᵛ) (u : Tmᵛ (Γᵛ ▷Rᵛ K) (type-of A [ pRᵛ {K = K} ]ᵛᵀ)) → {X : Tyᵛ Γᵛ i} → X ≡ω type-of A → Tmᵛ Γᵛ X
  completeᵛ v A K u {X} d = both (Whole-tm.syn u [ id ] same-types d) (retype {Aᴹ = raw (Whole-kan.val A)} {Whole-ty.val X} (is-type d) (completeᶜ (Whole-kan.val A) K {Whole-tm.syn u} (Whole-tm.val u) v))

  syn-complete : {v : Variables} {A : Kan Γᵛ i} {K : Regionᵛ Γᵛ} {u : Tmᵛ (Γᵛ ▷Rᵛ K) (type-of A [ pRᵛ {K = K} ]ᵛᵀ)} {X : Tyᵛ Γᵛ i} {d : X ≡ω type-of A} → ⌊ completeᵛ v A K u d ⌋ᵗ ≡ ⌊ u ⌋ᵗ [ id ] same-types d
  syn-complete = refl

  complete[]ᵛ : {v : Variables} {A : Kan Γᵛ i} {K : Regionᵛ Γᵛ} {u : Tmᵛ (Γᵛ ▷Rᵛ K) (type-of A [ pRᵛ {K = K} ]ᵛᵀ)} {X : Tyᵛ Γᵛ i} {d : X ≡ω type-of A} {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ i} {d' : Y ≡ω X [ σ ]ᵛᵀ} →
    completeᵛ v A K u d [ σ ]ᵛ d' ≡ω completeᵛ v (A [ σ ]ᴷᵛ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl) (type-at σ d' d)
  complete[]ᵛ {d = refl} {d' = refl} = refl
{-# REWRITE syn-complete complete[]ᵛ #-}

opaque
  unfolding completeᵛ

  -- Where the region is everything, the value is the one that is known.
  complete-everywhere : {v : Variables} {A : Kan Γᵛ i} {K : Regionᵛ Γᵛ} {u : Tmᵛ (Γᵛ ▷Rᵛ K) (type-of A [ pRᵛ {K = K} ]ᵛᵀ)} {X : Tyᵛ Γᵛ i} {d : X ≡ω type-of A} (f : Everywhere K) →
    completeᵛ v A K u d ≡ω u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ d
  complete-everywhere {v = v} {A} {K} {u} {d = refl} f = whole-tm (same-term {Aᴹ = raw (Whole-kan.val A)} refl λ Ψ γ x →
    complete-reached (moves (Whole-kan.val A) Ψ γ x) v Ψ id (⌊ u ⌋ᵗ [ γ ] refl) (known-over (Whole-kan.val A) K (Whole-tm.val u) x) (f Ψ γ x))

completed-at : {v : Variables} {A : Kan Γᵛ i} {K : Regionᵛ Γᵛ} {u : Tmᵛ (Γᵛ ▷Rᵛ K) (type-of A [ pRᵛ {K = K} ]ᵛᵀ)} (σ : Subᵛ Δᵛ Γᵛ) (f : Everywhere (K [ σ ]ᴿ)) → completeᵛ v A K u refl [ σ ]ᵛ refl ≡ω u [ _,Rᵛ_ {K = K} σ f ]ᵛ refl
completed-at {v = v} {A} {K} {u} σ f = complete-everywhere {v = v} {A [ σ ]ᴷᵛ} {K [ σ ]ᴿ} {u [ _↑Rᵛ {K = K} σ ]ᵛ refl} {d = refl} f

completed-inside : {v : Variables} {A : Kan Γᵛ i} {K : Regionᵛ Γᵛ} {u : Tmᵛ (Γᵛ ▷Rᵛ K) (type-of A [ pRᵛ {K = K} ]ᵛᵀ)} → completeᵛ v A K u refl [ pRᵛ {K = K} ]ᵛ refl ≡ω u
completed-inside {v = v} {A} {K} {u} = completed-at {v = v} {A} {K} {u} (pRᵛ {K = K}) (in-region {K = K})

same-completed : {v : Variables} {A : Kan Γᵛ i} {K : Regionᵛ Γᵛ} {u u' : Tmᵛ (Γᵛ ▷Rᵛ K) (type-of A [ pRᵛ {K = K} ]ᵛᵀ)} {X : Tyᵛ Γᵛ i} {d : X ≡ω type-of A} → u ≡ω u' → completeᵛ v A K u d ≡ω completeᵛ v A K u' d
same-completed refl = refl
