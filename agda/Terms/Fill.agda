module Terms.Fill where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Faces
open import Syntax.Kan

-- What a composition is on the way: at the start it is the base, on the face it is the sides, and at the finish it is the composition.
module Fill {Γ : Con} {i : Nat} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (a : Tm Γ A)
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where

  -- A side at a place, where the face is reached
  of-side : ∀ {Δ} (σ : Sub Δ Γ) (k : Int Δ) → r [ σ ]I ≡ finish → Tm Δ (A [ σ ]T)
  of-side σ k f = u [ (σ ,I k) ,F trans (cong (_[ σ ,I k ]I) c) f ] refl

  side-start : ∀ {Δ} (σ : Sub Δ Γ) (k : Int Δ) (f : r [ σ ]I ≡ finish) → k ≡ start → of-side σ k f ≡ a [ σ ] refl
  side-start σ k f refl = sym (cong (λ v → v [ σ ,F f ] refl) b)

  -- The sides up to the place k, at a place j on the way there
  module _ {Δ} (σ : Sub Δ Γ) (k j : Int Δ) where
    on-sides : Tm (Δ ▷F r [ σ ]I) (A [ σ ∘ pF ]T)
    on-sides = of-side (σ ∘ pF) ((k ∩ j) [ pF ]I) on-face

    agree : on-sides [ pF ] refl ≡ a [ σ ∘ pF ] refl [ second {r = r [ σ ]I} {opposite k} ] refl
    agree = side-start (σ ∘ pF ∘ pF) ((k ∩ j) [ pF ∘ pF ]I) (cong (_[ pF ]I) on-face) (cong (λ v → opposite v ∩ j [ pF ∘ pF ]I) (on-face {r = opposite (k [ pF ]I)}))

    opaque
      side : r [ σ ]I ∪ opposite k ≡ finish → Tm Δ (A [ σ ]T)
      side h = split {A = A [ σ ]T} {r [ σ ]I} {opposite k} h on-sides (a [ σ ∘ pF ] refl) agree refl

      side-on : (h : r [ σ ]I ∪ opposite k ≡ finish) (f : r [ σ ]I ≡ finish) → side h ≡ of-side σ (k ∩ j) f
      side-on h f = split-first {A = A [ σ ]T} {r = r [ σ ]I} {opposite k} {h} {on-sides} {a [ σ ∘ pF ] refl} {agree} {refl} f

      side-off : (h : r [ σ ]I ∪ opposite k ≡ finish) (f : opposite k ≡ finish) → side h ≡ a [ σ ] refl
      side-off h f = split-second {A = A [ σ ]T} {r = r [ σ ]I} {opposite k} {h} {on-sides} {a [ σ ∘ pF ] refl} {agree} {refl} f

  opaque
    unfolding side
    side[] : ∀ {Δ Θ} (σ : Sub Δ Γ) (k j : Int Δ) (h : r [ σ ]I ∪ opposite k ≡ finish) (τ : Sub Θ Δ) → side σ k j h [ τ ] refl ≡ side (σ ∘ τ) (k [ τ ]I) (j [ τ ]I) (cong (_[ τ ]I) h)
    side[] σ k j h τ = refl

  side-begins : ∀ {Δ} (σ : Sub Δ Γ) (k : Int Δ) (h : r [ σ ]I ∪ opposite k ≡ finish) → side σ k start h ≡ a [ σ ] refl
  side-begins σ k h = on-both {A = A [ σ ]T} {r [ σ ]I} {opposite k} h _ _
    (trans (side[] σ k start h pF) (trans (side-on (σ ∘ pF) (k [ pF ]I) start (cong (_[ pF ]I) h) on-face) (side-start (σ ∘ pF) start on-face refl)))
    (trans (side[] σ k start h pF) (side-off (σ ∘ pF) (k [ pF ]I) start (cong (_[ pF ]I) h) on-face))

  face : Int (Γ ▷I)
  face = r [ pI ]I ∪ opposite qI

  way-sides : Tm (Γ ▷I ▷I ▷F face [ pI ]I) (A [ pI ∘ pI ∘ pF ]T)
  way-sides = side (pI ∘ pI ∘ pF) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face

  meet : a [ pI ∘ pF {r = face} ] refl ≡ way-sides [ sides-start refl ] refl
  meet = sym (trans (side[] (pI ∘ pI ∘ pF) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face (sides-start {r = face} refl)) (side-begins (pI ∘ pF) (qI [ pF ]I) on-face))

  way-term : Tm (Γ ▷I) (A [ pI ]T)
  way-term = comp {A = A [ pI ]T} {face} {face [ pI ]I} refl way-sides (a [ pI ] refl) meet refl

  way-term-reached : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (h : face [ σ ]I ≡ finish) → way-term [ σ ] refl ≡ side (pI ∘ σ) (qI [ σ ]I) finish h
  way-term-reached σ h = trans (comp-reached {A = A [ pI ∘ σ ]T} {face [ σ ]I} {face [ σ ∘ pI ]I} {refl} {way-sides [ σ ↑I ↑F ] refl} {a [ pI ∘ σ ] refl} {cong (λ v → v [ σ ↑F ] refl) meet} h)
    (side[] (pI ∘ pI ∘ pF) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face ((σ ,I finish) ,F h))

  way-term-on : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (f : r [ pI ∘ σ ]I ≡ finish) → way-term [ σ ] refl ≡ of-side (pI ∘ σ) (qI [ σ ]I) f
  way-term-on σ f = trans (way-term-reached σ (cong (_∪ opposite (qI [ σ ]I)) f)) (side-on (pI ∘ σ) (qI [ σ ]I) finish (cong (_∪ opposite (qI [ σ ]I)) f) f)

  way-term-start : way-term [ ⟨ start ⟩I ] refl ≡ a
  way-term-start = trans (way-term-reached ⟨ start ⟩I refl) (side-off id start finish refl refl)

  -- The way, known only by its laws
  opaque
    fill : Tm (Γ ▷I) (A [ pI ]T)
    fill = way-term

    fill-is : fill ≡ way-term
    fill-is = refl

    fill-on : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (f : r [ pI ∘ σ ]I ≡ finish) → fill [ σ ] refl ≡ of-side (pI ∘ σ) (qI [ σ ]I) f
    fill-on σ f = way-term-on σ f

    fill-start : fill [ ⟨ start ⟩I ] refl ≡ a
    fill-start = way-term-start
