import Cubes.Decisions

module Valued.ArrivalMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Kan
open import Terms.Arrival using (turned-twice)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Covering Variables decisions
open import Valued.Splits Variables decisions
open import Valued.Ways Variables decisions
open import Valued.Compositions Variables decisions
open import Valued.Arrival Variables decisions

-- The way home stays the same when variables are replaced.
module _ {Γ Δ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ))
    (h : transpᵛ (L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ}) x refl ≡ω y [ pFᵛ {r = w} ]ᵛ refl)
    (wI : Int (⌊ Γ ⌋ ▷I)) (c : wI ≡ w [ pI ]I) (oI : Int (⌊ Γ ⌋ ▷I)) (co : oI ≡ opposite qI) (eI : Int (⌊ Γ ⌋ ▷I)) (ce : eI ≡ at-ends qI) (σ : Subᵛ Δ Γ) where
  private
    module B = Homeᵛ L w y x h wI c oI co eI ce
    wI' = wI [ ⌊ σ ⌋ˢ ↑I ]I
    c' = cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c
    oI' = oI [ ⌊ σ ⌋ˢ ↑I ]I
    eI' = eI [ ⌊ σ ⌋ˢ ↑I ]I
    module A = Homeᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (w [ ⌊ σ ⌋ˢ ]I) (y [ σ ]ᵛ refl) (x [ _↑Fᵛ {r = w} σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = w} σ) h) wI' c' oI' (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) co) eI' (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) ce)
    LF = L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ

  onward-moved : B.onwardᵛ [ _↑Fᵛ {r = w} σ ↑Iᵛ ]ᵛ refl ≡ω A.onwardᵛ
  onward-moved = transω (moved-terms (_↑Fᵛ {r = w} σ ↑Iᵛ) B.onwardᵛ-is) (transω (forth-moved LF start (unchanging-nowhereᵛ {A = LF}) x (_↑Fᵛ {r = w} σ)) (symω A.onwardᵛ-is))

  onward-at-moved : ∀ {Θ} (τ : Subᵛ Θ Δ) (f : w [ ⌊ σ ⌋ˢ ∘ ⌊ τ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Θ ⌋) → B.onward-at (σ ∘ᵛ τ) f k ≡ω A.onward-at τ f k
  onward-at-moved τ f k = moved-terms (_,Fᵛ_ {r = w [ ⌊ σ ⌋ˢ ]I} τ f ,Iᵛ k) onward-moved

  home-side-moved : B.home-sideᵛ [ _↑Fᵛ {r = wI} (σ ↑Iᵛ) ↑Iᵛ ]ᵛ refl ≡ω A.home-sideᵛ
  home-side-moved = onward-at-moved (pIᵛ ∘ᵛ pFᵛ {r = wI'} ∘ᵛ pIᵛ) (cong (_[ pI ]I) A.there) (turned (qI [ pF ∘ pI ]I ∩ qI))

  home-rest-moved : B.home-restᵛ [ _↑Fᵛ {r = oI} (σ ↑Iᵛ) ↑Iᵛ ]ᵛ refl ≡ω A.home-restᵛ
  home-rest-moved = refl

  homeward-moved : B.homewardᵛ [ σ ↑Iᵛ ]ᵛ refl ≡ω A.homewardᵛ
  homeward-moved = transω (moved-terms (σ ↑Iᵛ) B.homewardᵛ-is) (transω
    (along-moved-to B.Hᵛ wI oI B.home-fittingᵛ (σ ↑Iᵛ) home-side-moved home-rest-moved refl A.home-fittingᵛ) (symω A.homewardᵛ-is))

  home-moved : B.homeᵛ [ σ ]ᵛ refl ≡ω A.homeᵛ
  home-moved = moved-terms ⟨ finish ⟩Iᵛ homeward-moved

  leaving-moved : B.leavingᵛ [ σ ↑Iᵛ ]ᵛ refl ≡ω A.leavingᵛ
  leaving-moved = transω (moved-terms (σ ↑Iᵛ) B.leavingᵛ-is) (transω (forth-moved L start (unchanging-nowhereᵛ {A = L}) B.homeᵛ σ)
    (transω (congω (λ (v : Tmᵛ Δ (type-of L [ σ ,Iᵛ start ]ᵛᵀ)) → forthᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = L [ σ ↑Iᵛ ]ᴷᵛ}) v) home-moved) (symω A.leavingᵛ-is)))

  returning-moved : B.returningᵛ [ σ ↑Iᵛ ]ᵛ refl ≡ω A.returningᵛ
  returning-moved = congω (λ (v : Tmᵛ (Δ ▷Iᵛ) (type-of L [ (σ ∘ᵛ pIᵛ) ,Iᵛ turned qI ]ᵛᵀ)) → v [ pIᵛ ,Iᵛ turned qI ]ᵛ A.L-at pIᵛ (sym (turned-twice qI))) homeward-moved

  opaque
    unfolding Homeᵛ.end-sideᵛ

    end-side-moved : ∀ {Θ} (τ : Subᵛ Θ Δ) (j k : Int ⌊ Θ ⌋) (e : at-ends j ≡ finish) → B.end-sideᵛ (σ ∘ᵛ τ) j k e ≡ω A.end-sideᵛ τ j k e
    end-side-moved {Θ} τ j k e = from leaving-moved returning-moved _ _
      where
      from : {u u' v v' : Tmᵛ (Δ ▷Iᵛ) (type-of L [ σ ↑Iᵛ ]ᵛᵀ)} → u ≡ω u' → v ≡ω v' →
        (m : Agreeᵛ {A = type-of L [ (σ ∘ᵛ τ) ,Iᵛ k ]ᵛᵀ} {opposite j} {j} (u [ (τ ∘ᵛ pFᵛ {r = opposite j}) ,Iᵛ (k [ pF ]I) ]ᵛ refl) (v [ (τ ∘ᵛ pFᵛ {r = j}) ,Iᵛ (k [ pF ]I) ]ᵛ refl))
        (m' : Agreeᵛ {A = type-of L [ (σ ∘ᵛ τ) ,Iᵛ k ]ᵛᵀ} {opposite j} {j} (u' [ (τ ∘ᵛ pFᵛ {r = opposite j}) ,Iᵛ (k [ pF ]I) ]ᵛ refl) (v' [ (τ ∘ᵛ pFᵛ {r = j}) ,Iᵛ (k [ pF ]I) ]ᵛ refl)) →
        splitᵛ {A = type-of L [ (σ ∘ᵛ τ) ,Iᵛ k ]ᵛᵀ} {r = opposite j} {j} (ends-cover e) (u [ (τ ∘ᵛ pFᵛ {r = opposite j}) ,Iᵛ (k [ pF ]I) ]ᵛ refl) (v [ (τ ∘ᵛ pFᵛ {r = j}) ,Iᵛ (k [ pF ]I) ]ᵛ refl) m refl ≡ω
        splitᵛ {A = type-of L [ (σ ∘ᵛ τ) ,Iᵛ k ]ᵛᵀ} {r = opposite j} {j} (ends-cover e) (u' [ (τ ∘ᵛ pFᵛ {r = opposite j}) ,Iᵛ (k [ pF ]I) ]ᵛ refl) (v' [ (τ ∘ᵛ pFᵛ {r = j}) ,Iᵛ (k [ pF ]I) ]ᵛ refl) m' refl
      from refl refl m m' = refl

  settling-side-moved : B.settling-sideᵛ [ _↑Fᵛ {r = wI} (σ ↑Iᵛ) ↑Iᵛ ]ᵛ refl ≡ω A.settling-sideᵛ
  settling-side-moved = onward-at-moved (pIᵛ ∘ᵛ pFᵛ {r = wI'} ∘ᵛ pIᵛ) (cong (_[ pI ]I) A.there) qI

  settling-ends-moved : B.settling-endsᵛ [ _↑Fᵛ {r = eI} (σ ↑Iᵛ) ↑Iᵛ ]ᵛ refl ≡ω A.settling-endsᵛ
  settling-ends-moved = transω (B.end-sideᵛ[] (pIᵛ ∘ᵛ pFᵛ {r = eI} ∘ᵛ pIᵛ) (qI [ pF ∘ pI ]I) qI (cong (_[ pI ]I) (B.ending pF (on-face {r = eI}))) (_↑Fᵛ {r = eI} (σ ↑Iᵛ) ↑Iᵛ))
    (end-side-moved (pIᵛ ∘ᵛ pFᵛ {r = eI'} ∘ᵛ pIᵛ) (qI [ pF ∘ pI ]I) qI (cong (_[ pI ]I) (A.ending pF (on-face {r = eI'}))))

  settling-moved : B.settlingᵛ [ σ ↑Iᵛ ]ᵛ refl ≡ω A.settlingᵛ
  settling-moved = transω (moved-terms (σ ↑Iᵛ) B.settlingᵛ-is) (transω
    (plain-along-moved-to B.Jᵛ wI eI B.settling-fittingᵛ (σ ↑Iᵛ) settling-side-moved settling-ends-moved (moved-terms pIᵛ home-moved) A.settling-fittingᵛ) (symω A.settlingᵛ-is))
