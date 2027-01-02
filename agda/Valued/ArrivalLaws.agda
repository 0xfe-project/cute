import Cubes.Decisions

module Valued.ArrivalLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Kan
open import Terms.Compositions using (Fitting; compose-along; plain-along)
open import Terms.Ways using (forth)
open import Terms.TypesEqual using (unchanging-nowhere)
open import Terms.Arrival using (turned-twice; module Home)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Covering Variables decisions
open import Valued.Splits Variables decisions
open import Valued.Ways Variables decisions
open import Valued.Compositions Variables decisions
open import Valued.Arrival Variables decisions

-- The terms of the way home are the ones that the rules give.
module _ {Γ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ))
    (h : transpᵛ (L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ}) x refl ≡ω y [ pFᵛ {r = w} ]ᵛ refl) where
  private
    module V = Homeᵛ L w y x h (w [ pI ]I) refl (opposite qI) refl (at-ends qI) refl
    wI = w [ pI ]I
    module P = Home ⌊ type-of L ⌋ᵀ w ⌊ y ⌋ᵗ ⌊ x ⌋ᵗ (same-terms h)

  syn-home-side : ⌊ V.home-sideᵛ ⌋ᵗ ≡ P.home-side
  syn-home-side = cong (_[ ((pI ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = wI})) ,I turned (qI [ pF ∘ pI ]I ∩ qI) ] refl) V.syn-onward

  opaque
    unfolding Home.homeward Homeᵛ.homewardᵛ

    syn-homeward : ⌊ V.homewardᵛ ⌋ᵗ ≡ P.homeward
    syn-homeward = from syn-home-side P.home-fitting
      where
      from : ∀ {u} → ⌊ V.home-sideᵛ ⌋ᵗ ≡ u → (m : Fitting ⌊ type-of V.Hᵛ ⌋ᵀ wI (opposite qI) u P.home-rest (⌊ y ⌋ᵗ [ pI ] refl)) →
        ⌊ V.homewardᵛ ⌋ᵗ ≡ compose-along ⌊ type-of V.Hᵛ ⌋ᵀ wI (opposite qI) u P.home-rest (⌊ y ⌋ᵗ [ pI ] refl) m
      from refl m = syn-compose-along V.Hᵛ wI (opposite qI) V.home-sideᵛ V.home-restᵛ (y [ pIᵛ ]ᵛ refl) V.home-fittingᵛ m

  syn-home : ⌊ V.homeᵛ ⌋ᵗ ≡ P.home
  syn-home = cong (_[ ⟨ finish ⟩I ] refl) syn-homeward

  opaque
    unfolding Home.leaving

    syn-leaving : ⌊ V.leavingᵛ ⌋ᵗ ≡ P.leaving
    syn-leaving = trans (same-terms V.leavingᵛ-is) (trans (syn-forth L start (unchanging-nowhereᵛ {A = L}) {V.homeᵛ}) (cong (forth ⌊ type-of L ⌋ᵀ start (unchanging-nowhere {A = ⌊ type-of L ⌋ᵀ})) syn-home))

  syn-returning : ⌊ V.returningᵛ ⌋ᵗ ≡ P.returning
  syn-returning = cong (_[ pI ,I turned qI ] cong (λ k → ⌊ type-of L ⌋ᵀ [ pI ,I k ]T) (sym (turned-twice qI))) syn-homeward

  opaque
    unfolding Home.end-side Homeᵛ.end-sideᵛ

    syn-end-side : ∀ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) (j k : Int ⌊ Δ ⌋) (e : at-ends j ≡ finish) → ⌊ V.end-sideᵛ σ j k e ⌋ᵗ ≡ P.end-side ⌊ σ ⌋ˢ j k e
    syn-end-side σ j k e = from syn-leaving syn-returning _
      where
      from : ∀ {u v} → ⌊ V.leavingᵛ ⌋ᵗ ≡ u → ⌊ V.returningᵛ ⌋ᵗ ≡ v → (m : u [ (⌊ σ ⌋ˢ ∘ pF {r = opposite j} ∘ pF) ,I (k [ pF ∘ pF ]I) ] refl ≡ v [ (⌊ σ ⌋ˢ ∘ pF {r = opposite j} ∘ pF) ,I (k [ pF ∘ pF ]I) ] refl) →
        ⌊ V.end-sideᵛ σ j k e ⌋ᵗ ≡ split {A = ⌊ type-of L ⌋ᵀ [ ⌊ σ ⌋ˢ ,I k ]T} {opposite j} {j} (ends-cover e) (u [ (⌊ σ ⌋ˢ ∘ pF) ,I (k [ pF ]I) ] refl) (v [ (⌊ σ ⌋ˢ ∘ pF) ,I (k [ pF ]I) ] refl) m refl
      from refl refl m = refl

  opaque
    unfolding Home.settling Homeᵛ.settlingᵛ

    syn-settling : ⌊ V.settlingᵛ ⌋ᵗ ≡ P.settling
    syn-settling = from (cong (_[ ((pI ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = wI})) ,I qI ] refl) V.syn-onward)
        (syn-end-side (pIᵛ ∘ᵛ pFᵛ {r = at-ends qI} ∘ᵛ pIᵛ) (qI [ pF ∘ pI ]I) qI (cong (_[ pI ]I) (on-face {r = at-ends qI}))) (cong (_[ pI ] refl) syn-home) P.settling-fitting
      where
      from : ∀ {u v a} → ⌊ V.settling-sideᵛ ⌋ᵗ ≡ u → ⌊ V.settling-endsᵛ ⌋ᵗ ≡ v → ⌊ V.homeᵛ [ pIᵛ ]ᵛ refl ⌋ᵗ ≡ a → (m : Fitting ⌊ type-of V.Jᵛ ⌋ᵀ wI (at-ends qI) u v a) →
        ⌊ V.settlingᵛ ⌋ᵗ ≡ plain-along ⌊ type-of V.Jᵛ ⌋ᵀ wI (at-ends qI) u v a m
      from refl refl refl m = syn-plain-along V.Jᵛ wI (at-ends qI) V.settling-sideᵛ V.settling-endsᵛ (V.homeᵛ [ pIᵛ ]ᵛ refl) V.settling-fittingᵛ m
