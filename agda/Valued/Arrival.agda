import Cubes.Decisions

module Valued.Arrival (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Kan
open import Terms.Compositions using (Fitting; compose-along; plain-along)
open import Terms.Arrival using (turned-twice; module Home)
open import Valued.Splits Variables decisions
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Covering Variables decisions
open import Valued.Ways Variables decisions
open import Valued.Compositions Variables decisions

-- The way home of an element at the finish of a line of types, together with the values
module Homeᵛ {Γ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ))
    (h : transpᵛ (L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ}) x refl ≡ω y [ pFᵛ {r = w} ]ᵛ refl)
    (wI : Int (⌊ Γ ⌋ ▷I)) (c : wI ≡ w [ pI ]I) (oI : Int (⌊ Γ ⌋ ▷I)) (co : oI ≡ opposite qI) (eI : Int (⌊ Γ ⌋ ▷I)) (ce : eI ≡ at-ends qI) where

  private
    LF : Kan (Γ ▷Fᵛ w ▷Iᵛ) i
    LF = L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ
    never = unchanging-nowhereᵛ {A = LF}

  Hᵛ : Kan (Γ ▷Iᵛ ▷Iᵛ) i
  Hᵛ = L [ (pIᵛ ∘ᵛ pIᵛ) ,Iᵛ turned (qI [ pI ]I ∩ qI) ]ᴷᵛ

  opaque
    unfolding Home.onward

    onwardᵛ : Tmᵛ (Γ ▷Fᵛ w ▷Iᵛ) (type-of L [ pFᵛ {r = w} ↑Iᵛ ]ᵛᵀ)
    onwardᵛ = forthᵛ LF start never x

    onwardᵛ-is : onwardᵛ ≡ω forthᵛ LF start never x
    onwardᵛ-is = refl

    onward-startᵛ : onwardᵛ [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω x
    onward-startᵛ = forth-startᵛ LF start never x

    onward-finishᵛ : onwardᵛ [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y [ pFᵛ {r = w} ]ᵛ refl
    onward-finishᵛ = transω (forth-finishᵛ LF start never x) h

    syn-onward : ⌊ onwardᵛ ⌋ᵗ ≡ Home.onward ⌊ type-of L ⌋ᵀ w ⌊ y ⌋ᵗ ⌊ x ⌋ᵗ (same-terms h)
    syn-onward = syn-forth LF start never {x}

  onward-at : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) → Tmᵛ Δ (type-of L [ σ ,Iᵛ k ]ᵛᵀ)
  onward-at σ f k = onwardᵛ [ _,Fᵛ_ {r = w} σ f ,Iᵛ k ]ᵛ refl

  -- The face w over the line
  there : w [ pI ∘ pF {r = wI} ]I ≡ finish
  there = trans (sym (cong (_[ pF ]I) c)) (on-face {r = wI})

  over : ∀ {Δ : Con} (σ : Sub Δ (⌊ Γ ⌋ ▷I)) → wI [ σ ]I ≡ finish → w [ pI ∘ σ ]I ≡ finish
  over σ f = trans (sym (cong (_[ σ ]I) c)) f

  home-sideᵛ : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ wI ▷Iᵛ) (type-of Hᵛ [ pFᵛ {r = wI} ↑Iᵛ ]ᵛᵀ)
  home-sideᵛ = onward-at (pIᵛ ∘ᵛ pFᵛ {r = wI} ∘ᵛ pIᵛ) (cong (_[ pI ]I) there) (turned (qI [ pF ∘ pI ]I ∩ qI))

  H-at : ∀ {Δ} (σ : Subᵛ Δ Γ) (k k' : Int ⌊ Δ ⌋) → k ≡ k' → (j : Int (⌊ Δ ⌋ ▷I)) → type-of L [ (σ ∘ᵛ pIᵛ) ,Iᵛ turned (k [ pI ]I ∩ j) ]ᵛᵀ ≡ω type-of L [ (σ ∘ᵛ pIᵛ) ,Iᵛ turned (k' [ pI ]I ∩ j) ]ᵛᵀ
  H-at σ k k' refl j = refl

  not-yet : ∀ {Δ : Con} (σ : Sub Δ (⌊ Γ ⌋ ▷I)) → oI [ σ ]I ≡ finish → qI [ σ ]I ≡ start
  not-yet σ g = cong opposite (trans (sym (cong (_[ σ ]I) co)) g)

  home-restᵛ : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ oI ▷Iᵛ) (type-of Hᵛ [ pFᵛ {r = oI} ↑Iᵛ ]ᵛᵀ)
  home-restᵛ = y [ pIᵛ ∘ᵛ pFᵛ {r = oI} ∘ᵛ pIᵛ ]ᵛ H-at (pIᵛ ∘ᵛ pFᵛ {r = oI}) (qI [ pF ]I) start (not-yet pF (on-face {r = oI})) qI

  not-begunᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) (e : k ≡ start) →
    onward-at (σ ∘ᵛ pIᵛ) (cong (_[ pI ]I) f) (turned (k [ pI ]I ∩ qI)) ≡ω y [ σ ∘ᵛ pIᵛ ]ᵛ H-at σ k start e qI
  not-begunᵛ σ f k refl = moved-terms (_,Fᵛ_ {r = w} (σ ∘ᵛ pIᵛ) (cong (_[ pI ]I) f)) onward-finishᵛ

  home-fittingᵛ : Fittingᵛ Hᵛ wI oI home-sideᵛ home-restᵛ (y [ pIᵛ ]ᵛ refl)
  home-fittingᵛ = fittingᵛ (symω (moved-terms (_,Fᵛ_ {r = w} (pIᵛ ∘ᵛ pFᵛ {r = wI}) there) onward-finishᵛ)) refl
    (λ σ f g → not-begunᵛ (pIᵛ ∘ᵛ σ) (over ⌊ σ ⌋ˢ f) (qI [ ⌊ σ ⌋ˢ ]I) (not-yet ⌊ σ ⌋ˢ g))

  opaque
    unfolding Home.homeward

    homewardᵛ : Tmᵛ (Γ ▷Iᵛ) (type-of L [ pIᵛ ,Iᵛ turned qI ]ᵛᵀ)
    homewardᵛ = compose-alongᵛ Hᵛ wI oI home-sideᵛ home-restᵛ (y [ pIᵛ ]ᵛ refl) home-fittingᵛ

    homewardᵛ-is : homewardᵛ ≡ω compose-alongᵛ Hᵛ wI oI home-sideᵛ home-restᵛ (y [ pIᵛ ]ᵛ refl) home-fittingᵛ
    homewardᵛ-is = refl

    homeward-startᵛ : homewardᵛ [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω y
    homeward-startᵛ = compose-along-secondᵛ Hᵛ wI oI home-sideᵛ home-restᵛ (y [ pIᵛ ]ᵛ refl) home-fittingᵛ ⟨ start ⟩Iᵛ (cong (_[ ⟨ start ⟩I ]I) co)

    homeward-onᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) → homewardᵛ [ σ ,Iᵛ k ]ᵛ refl ≡ω onward-at σ f (turned k)
    homeward-onᵛ σ f k = compose-along-firstᵛ Hᵛ wI oI home-sideᵛ home-restᵛ (y [ pIᵛ ]ᵛ refl) home-fittingᵛ (σ ,Iᵛ k) (trans (cong (_[ ⌊ σ ⌋ˢ ,I k ]I) c) f)

  homeᵛ : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)
  homeᵛ = homewardᵛ [ ⟨ finish ⟩Iᵛ ]ᵛ refl

  home-onᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) → homeᵛ [ σ ]ᵛ refl ≡ω x [ _,Fᵛ_ {r = w} σ f ]ᵛ refl
  home-onᵛ σ f = transω (homeward-onᵛ σ f finish) (moved-terms (_,Fᵛ_ {r = w} σ f) onward-startᵛ)

  opaque
    unfolding Home.leaving

    leavingᵛ : Tmᵛ (Γ ▷Iᵛ) (type-of L)
    leavingᵛ = forthᵛ L start (unchanging-nowhereᵛ {A = L}) homeᵛ

    leavingᵛ-is : leavingᵛ ≡ω forthᵛ L start (unchanging-nowhereᵛ {A = L}) homeᵛ
    leavingᵛ-is = refl

    leaving-startᵛ : leavingᵛ [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω homeᵛ
    leaving-startᵛ = forth-startᵛ L start (unchanging-nowhereᵛ {A = L}) homeᵛ

    leaving-finishᵛ : leavingᵛ [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω transpᵛ L start (unchanging-nowhereᵛ {A = L}) homeᵛ refl
    leaving-finishᵛ = forth-finishᵛ L start (unchanging-nowhereᵛ {A = L}) homeᵛ

  leaving-onᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) → leavingᵛ [ σ ,Iᵛ k ]ᵛ refl ≡ω onward-at σ f k
  leaving-onᵛ {Δ} σ f k = transω (moved-terms (σ ,Iᵛ k) leavingᵛ-is) (transω (moved-terms ⟨ k ⟩Iᵛ (forth-moved L start (unchanging-nowhereᵛ {A = L}) homeᵛ σ))
    (transω (congω (λ (v : Tmᵛ Δ (type-of L [ σ ,Iᵛ start ]ᵛᵀ)) → forthᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = L [ σ ↑Iᵛ ]ᴷᵛ}) v [ ⟨ k ⟩Iᵛ ]ᵛ refl) (home-onᵛ σ f))
      (symω (transω (moved-terms (_,Fᵛ_ {r = w} σ f ,Iᵛ k) onwardᵛ-is) (moved-terms ⟨ k ⟩Iᵛ (forth-moved LF start never x (_,Fᵛ_ {r = w} σ f)))))))

  L-at : ∀ {Δ} (σ : Subᵛ Δ Γ) {k k' : Int ⌊ Δ ⌋} → k ≡ k' → type-of L [ σ ,Iᵛ k ]ᵛᵀ ≡ω type-of L [ σ ,Iᵛ k' ]ᵛᵀ
  L-at σ refl = refl

  returningᵛ : Tmᵛ (Γ ▷Iᵛ) (type-of L)
  returningᵛ = homewardᵛ [ pIᵛ ,Iᵛ turned qI ]ᵛ L-at pIᵛ (sym (turned-twice qI))

  returning-onᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) → returningᵛ [ σ ,Iᵛ k ]ᵛ refl ≡ω onward-at σ f k
  returning-onᵛ {Δ} σ f k = transω (congω (λ (v : Tmᵛ Δ (type-of L [ σ ,Iᵛ turned (turned k) ]ᵛᵀ)) → v [ idᵛ ]ᵛ L-at σ (sym (turned-twice k))) (homeward-onᵛ σ f (turned k))) (at-same (sym (turned-twice k)))
    where
    at-same : ∀ {k k'} (e : k ≡ k') → onward-at σ f k' [ idᵛ ]ᵛ L-at σ e ≡ω onward-at σ f k
    at-same refl = refl

  returning-startᵛ : returningᵛ [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω homeᵛ
  returning-startᵛ = refl

  returning-finishᵛ : returningᵛ [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y
  returning-finishᵛ = homeward-startᵛ

  -- The two ends of the path
  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) (j k : Int ⌊ Δ ⌋) where
    ends-apartᵛ : opposite j [ pF {r = opposite j} ∘ pF {r = j [ pF ]I} ]I ≡ finish → j [ pF {r = opposite j} ∘ pF {r = j [ pF ]I} ]I ≡ finish → start ≡ finish
    ends-apartᵛ e f = trans (cong opposite (sym f)) e

    private
      to-end : (e : Int ⌊ Δ ⌋) → Subᵛ (Δ ▷Fᵛ e) (Γ ▷Iᵛ)
      to-end e = (σ ∘ᵛ pFᵛ {r = e}) ,Iᵛ (k [ pF ]I)

    ends-meetᵛ : Agreeᵛ {A = type-of L [ σ ,Iᵛ k ]ᵛᵀ} {opposite j} {j} (leavingᵛ [ to-end (opposite j) ]ᵛ refl) (returningᵛ [ to-end j ]ᵛ refl)
    ends-meetᵛ = nowhere-terms (ends-apartᵛ (cong (_[ pF ]I) on-face) on-face) _ _

    opaque
      unfolding Home.end-side

      end-sideᵛ : at-ends j ≡ finish → Tmᵛ Δ (type-of L [ σ ,Iᵛ k ]ᵛᵀ)
      end-sideᵛ h = splitᵛ {A = type-of L [ σ ,Iᵛ k ]ᵛᵀ} {r = opposite j} {j} (ends-cover h) (leavingᵛ [ to-end (opposite j) ]ᵛ refl) (returningᵛ [ to-end j ]ᵛ refl) ends-meetᵛ refl

      end-side-startᵛ : (h : at-ends j ≡ finish) (f : opposite j ≡ finish) → end-sideᵛ h ≡ω leavingᵛ [ σ ,Iᵛ k ]ᵛ refl
      end-side-startᵛ h f = split-firstᵛ {A = type-of L [ σ ,Iᵛ k ]ᵛᵀ} {r = opposite j} {j} {ends-cover h} {leavingᵛ [ to-end (opposite j) ]ᵛ refl} {returningᵛ [ to-end j ]ᵛ refl} {ends-meetᵛ} {refl} f

      end-side-finishᵛ : (h : at-ends j ≡ finish) (f : j ≡ finish) → end-sideᵛ h ≡ω returningᵛ [ σ ,Iᵛ k ]ᵛ refl
      end-side-finishᵛ h f = split-secondᵛ {A = type-of L [ σ ,Iᵛ k ]ᵛᵀ} {r = opposite j} {j} {ends-cover h} {leavingᵛ [ to-end (opposite j) ]ᵛ refl} {returningᵛ [ to-end j ]ᵛ refl} {ends-meetᵛ} {refl} f

  opaque
    unfolding end-sideᵛ

    end-sideᵛ[] : ∀ {Δ Θ} (σ : Subᵛ Δ Γ) (j k : Int ⌊ Δ ⌋) (h : at-ends j ≡ finish) (τ : Subᵛ Θ Δ) → end-sideᵛ σ j k h [ τ ]ᵛ refl ≡ω end-sideᵛ (σ ∘ᵛ τ) (j [ ⌊ τ ⌋ˢ ]I) (k [ ⌊ τ ⌋ˢ ]I) (cong (_[ ⌊ τ ⌋ˢ ]I) h)
    end-sideᵛ[] σ j k h τ = refl

  end-side-beginsᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (j : Int ⌊ Δ ⌋) (h : at-ends j ≡ finish) → end-sideᵛ σ j start h ≡ω homeᵛ [ σ ]ᵛ refl
  end-side-beginsᵛ σ j h = on-both-terms {r = opposite j} {j} (ends-cover h)
    (transω (end-sideᵛ[] σ j start h (pFᵛ {r = opposite j})) (transω (end-side-startᵛ (σ ∘ᵛ pFᵛ {r = opposite j}) (j [ pF ]I) start (cong (_[ pF ]I) h) on-face) (moved-terms (σ ∘ᵛ pFᵛ {r = opposite j}) leaving-startᵛ)))
    (transω (end-sideᵛ[] σ j start h (pFᵛ {r = j})) (transω (end-side-finishᵛ (σ ∘ᵛ pFᵛ {r = j}) (j [ pF ]I) start (cong (_[ pF ]I) h) on-face) (moved-terms (σ ∘ᵛ pFᵛ {r = j}) returning-startᵛ)))

  end-side-onᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) (j k : Int ⌊ Δ ⌋) (h : at-ends j ≡ finish) → end-sideᵛ σ j k h ≡ω onward-at σ f k
  end-side-onᵛ σ f j k h = on-both-terms {r = opposite j} {j} (ends-cover h)
    (transω (end-sideᵛ[] σ j k h (pFᵛ {r = opposite j})) (transω (end-side-startᵛ (σ ∘ᵛ pFᵛ {r = opposite j}) (j [ pF ]I) (k [ pF ]I) (cong (_[ pF ]I) h) on-face) (leaving-onᵛ (σ ∘ᵛ pFᵛ {r = opposite j}) (cong (_[ pF ]I) f) (k [ pF ]I))))
    (transω (end-sideᵛ[] σ j k h (pFᵛ {r = j})) (transω (end-side-finishᵛ (σ ∘ᵛ pFᵛ {r = j}) (j [ pF ]I) (k [ pF ]I) (cong (_[ pF ]I) h) on-face) (returning-onᵛ (σ ∘ᵛ pFᵛ {r = j}) (cong (_[ pF ]I) f) (k [ pF ]I))))

  Jᵛ : Kan (Γ ▷Iᵛ ▷Iᵛ) i
  Jᵛ = L [ (pIᵛ ∘ᵛ pIᵛ) ,Iᵛ qI ]ᴷᵛ

  settling-sideᵛ : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ wI ▷Iᵛ) (type-of Jᵛ [ pFᵛ {r = wI} ↑Iᵛ ]ᵛᵀ)
  settling-sideᵛ = onward-at (pIᵛ ∘ᵛ pFᵛ {r = wI} ∘ᵛ pIᵛ) (cong (_[ pI ]I) there) qI

  ending : ∀ {Δ : Con} (σ : Sub Δ (⌊ Γ ⌋ ▷I)) → eI [ σ ]I ≡ finish → at-ends (qI [ σ ]I) ≡ finish
  ending σ g = trans (sym (cong (_[ σ ]I) ce)) g

  settling-endsᵛ : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ eI ▷Iᵛ) (type-of Jᵛ [ pFᵛ {r = eI} ↑Iᵛ ]ᵛᵀ)
  settling-endsᵛ = end-sideᵛ (pIᵛ ∘ᵛ pFᵛ {r = eI} ∘ᵛ pIᵛ) (qI [ pF ∘ pI ]I) qI (cong (_[ pI ]I) (ending pF (on-face {r = eI})))

  ends-atᵛ : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (g : eI [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) → settling-endsᵛ [ _,Fᵛ_ {r = eI} σ g ,Iᵛ k ]ᵛ refl ≡ω end-sideᵛ (pIᵛ ∘ᵛ σ) (qI [ ⌊ σ ⌋ˢ ]I) k (ending ⌊ σ ⌋ˢ g)
  ends-atᵛ σ g k = end-sideᵛ[] (pIᵛ ∘ᵛ pFᵛ {r = eI} ∘ᵛ pIᵛ) (qI [ pF ∘ pI ]I) qI (cong (_[ pI ]I) (ending pF (on-face {r = eI}))) (_,Fᵛ_ {r = eI} σ g ,Iᵛ k)

  settling-fittingᵛ : Fittingᵛ Jᵛ wI eI settling-sideᵛ settling-endsᵛ (homeᵛ [ pIᵛ ]ᵛ refl)
  settling-fittingᵛ = fittingᵛ (transω (home-onᵛ (pIᵛ ∘ᵛ pFᵛ {r = wI}) there) (symω (moved-terms (_,Fᵛ_ {r = w} (pIᵛ ∘ᵛ pFᵛ {r = wI}) there) onward-startᵛ)))
    (symω (transω (ends-atᵛ (pFᵛ {r = eI}) on-face start) (end-side-beginsᵛ (pIᵛ ∘ᵛ pFᵛ {r = eI}) (qI [ pF ]I) (ending pF on-face))))
    (λ σ f g → symω (transω (ends-atᵛ (σ ∘ᵛ pIᵛ) (cong (_[ pI ]I) g) qI) (end-side-onᵛ (pIᵛ ∘ᵛ σ ∘ᵛ pIᵛ) (cong (_[ pI ]I) (over ⌊ σ ⌋ˢ f)) (qI [ ⌊ σ ⌋ˢ ∘ pI ]I) qI (cong (_[ pI ]I) (ending ⌊ σ ⌋ˢ g)))))

  opaque
    unfolding Home.settling

    settlingᵛ : Tmᵛ (Γ ▷Iᵛ) (type-of L [ ⟨ finish ⟩Iᵛ ∘ᵛ pIᵛ ]ᵛᵀ)
    settlingᵛ = plain-alongᵛ Jᵛ wI eI settling-sideᵛ settling-endsᵛ (homeᵛ [ pIᵛ ]ᵛ refl) settling-fittingᵛ

    settlingᵛ-is : settlingᵛ ≡ω plain-alongᵛ Jᵛ wI eI settling-sideᵛ settling-endsᵛ (homeᵛ [ pIᵛ ]ᵛ refl) settling-fittingᵛ
    settlingᵛ-is = refl

    settling-startᵛ : settlingᵛ [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω transpᵛ L start (unchanging-nowhereᵛ {A = L}) homeᵛ refl
    settling-startᵛ = transω (plain-along-secondᵛ Jᵛ wI eI settling-sideᵛ settling-endsᵛ (homeᵛ [ pIᵛ ]ᵛ refl) settling-fittingᵛ ⟨ start ⟩Iᵛ (trans (cong (_[ ⟨ start ⟩I ]I) ce) at-ends-start))
      (transω (ends-atᵛ ⟨ start ⟩Iᵛ (trans (cong (_[ ⟨ start ⟩I ]I) ce) at-ends-start) finish) (transω (end-side-startᵛ idᵛ start finish at-ends-start refl) leaving-finishᵛ))

    settling-finishᵛ : settlingᵛ [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y
    settling-finishᵛ = transω (plain-along-secondᵛ Jᵛ wI eI settling-sideᵛ settling-endsᵛ (homeᵛ [ pIᵛ ]ᵛ refl) settling-fittingᵛ ⟨ finish ⟩Iᵛ (trans (cong (_[ ⟨ finish ⟩I ]I) ce) at-ends-finish))
      (transω (ends-atᵛ ⟨ finish ⟩Iᵛ (trans (cong (_[ ⟨ finish ⟩I ]I) ce) at-ends-finish) finish) (transω (end-side-finishᵛ idᵛ finish finish at-ends-finish refl) returning-finishᵛ))

    settling-onᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) → settlingᵛ [ σ ,Iᵛ k ]ᵛ refl ≡ω y [ σ ]ᵛ refl
    settling-onᵛ σ f k = transω (plain-along-firstᵛ Jᵛ wI eI settling-sideᵛ settling-endsᵛ (homeᵛ [ pIᵛ ]ᵛ refl) settling-fittingᵛ (σ ,Iᵛ k) (trans (cong (_[ ⌊ σ ⌋ˢ ,I k ]I) c) f)) (moved-terms (_,Fᵛ_ {r = w} σ f) onward-finishᵛ)
