module Composition.Fill where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Faces
open import Composition

-- What a composition is on the way: at the start it is the base, on the face it is the sides, and at the finish it is the composition.
module Fill {Γ : Con} {i : Nat} {A : Ty Γ i} (C : Composition A) {Δ} (σ : Sub Δ Γ) {r : Int Δ} {s : Int (Δ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pI ∘ pF ]T)) (a : Tm Δ (A [ σ ]T)) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where

  reaches : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → r [ δ ]I ≡ finish → s [ δ ,I k ]I ≡ finish
  reaches δ k f = trans (cong (_[ δ ,I k ]I) c) f

  of-side : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → r [ δ ]I ≡ finish → Tm Θ (A [ σ ∘ δ ]T)
  of-side δ k f = u [ (δ ,I k) ,F reaches δ k f ] refl

  side-at-start : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) (f : r [ δ ]I ≡ finish) → k ≡ start → of-side δ k f ≡ a [ δ ] refl
  side-at-start δ k f refl = sym (cong (λ v → v [ δ ,F f ] refl) b)

  -- The sides up to the place k, at a place j on the way there
  module _ {Θ} (δ : Sub Θ Δ) (k j : Int Θ) where
    first : Tm (Θ ▷F r [ δ ]I) (A [ σ ∘ δ ∘ pF ]T)
    first = of-side (δ ∘ pF) ((k ∩ j) [ pF ]I) on-face

    agree : first [ pF ] refl ≡ a [ δ ∘ pF ] refl [ second {r = r [ δ ]I} {opposite k} ] refl
    agree = side-at-start (δ ∘ pF ∘ pF) ((k ∩ j) [ pF ∘ pF ]I) (cong (_[ pF ]I) on-face)
      (cong (λ v → opposite v ∩ j [ pF ∘ pF ]I) (on-face {r = opposite (k [ pF ]I)}))

    opaque
      side : r [ δ ]I ∪ opposite k ≡ finish → Tm Θ (A [ σ ∘ δ ]T)
      side h = split {A = A [ σ ∘ δ ]T} {r [ δ ]I} {opposite k} h first (a [ δ ∘ pF ] refl) agree refl

      side-on : (h : r [ δ ]I ∪ opposite k ≡ finish) (f : r [ δ ]I ≡ finish) → side h ≡ of-side δ (k ∩ j) f
      side-on h f = split-first {A = A [ σ ∘ δ ]T} {r = r [ δ ]I} {opposite k} {h} {first} {a [ δ ∘ pF ] refl} {agree} {refl} f

      side-off : (h : r [ δ ]I ∪ opposite k ≡ finish) (f : opposite k ≡ finish) → side h ≡ a [ δ ] refl
      side-off h f = split-second {A = A [ σ ∘ δ ]T} {r = r [ δ ]I} {opposite k} {h} {first} {a [ δ ∘ pF ] refl} {agree} {refl} f

  opaque
    unfolding side
    side[] : ∀ {Θ Ω} (δ : Sub Θ Δ) (k j : Int Θ) (h : r [ δ ]I ∪ opposite k ≡ finish) (τ : Sub Ω Θ) →
      side δ k j h [ τ ] refl ≡ side (δ ∘ τ) (k [ τ ]I) (j [ τ ]I) (cong (_[ τ ]I) h)
    side[] δ k j h τ = refl

  side-start : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) (h : r [ δ ]I ∪ opposite k ≡ finish) → side δ k start h ≡ a [ δ ] refl
  side-start δ k h = on-both {A = A [ σ ∘ δ ]T} {r [ δ ]I} {opposite k} h _ _
    (trans (side[] δ k start h pF) (trans (side-on (δ ∘ pF) (k [ pF ]I) start (cong (_[ pF ]I) h) on-face) (side-at-start (δ ∘ pF) start on-face refl)))
    (trans (side[] δ k start h pF) (side-off (δ ∘ pF) (k [ pF ]I) start (cong (_[ pF ]I) h) on-face))

  module _ {Θ} (δ : Sub Θ Δ) (k : Int Θ) where
    face : Int Θ
    face = r [ δ ]I ∪ opposite k

    sides : Tm (Θ ▷I ▷F face [ pI ]I) (A [ σ ∘ δ ∘ pI ∘ pF ]T)
    sides = side (δ ∘ pI ∘ pF) (k [ pI ∘ pF ]I) (qI [ pF ]I) on-face

    meet : a [ δ ∘ pF {r = face} ] refl ≡ sides [ sides-start refl ] refl
    meet = sym (trans (side[] (δ ∘ pI ∘ pF) (k [ pI ∘ pF ]I) (qI [ pF ]I) on-face (sides-start {r = face} refl)) (side-start (δ ∘ pF) (k [ pF ]I) on-face))

    fill : Tm Θ (A [ σ ∘ δ ]T)
    fill = compose C (σ ∘ δ) {face} {face [ pI ]I} refl sides (a [ δ ] refl) meet

    fill-reached : (h : face ≡ finish) → fill ≡ side δ k finish h
    fill-reached h = trans (compose-reached C {σ = σ ∘ δ} {face} {face [ pI ]I} {refl} {sides} {a [ δ ] refl} {meet} h)
      (side[] (δ ∘ pI ∘ pF) (k [ pI ∘ pF ]I) (qI [ pF ]I) on-face (sides-finish refl h))

    fill-on : (f : r [ δ ]I ≡ finish) → fill ≡ of-side δ k f
    fill-on f = trans (fill-reached (cong (_∪ opposite k) f)) (side-on δ k finish (cong (_∪ opposite k) f) f)

  fill-start : ∀ {Θ} (δ : Sub Θ Δ) → fill δ start ≡ a [ δ ] refl
  fill-start δ = trans (fill-reached δ start refl) (side-off δ start finish refl refl)

  fill[] : ∀ {Θ Ω} (δ : Sub Θ Δ) (k : Int Θ) (τ : Sub Ω Θ) → fill δ k [ τ ] refl ≡ fill (δ ∘ τ) (k [ τ ]I)
  fill[] δ k τ = moved C {σ ∘ δ} {face δ k} {face δ k [ pI ]I} {refl} {sides δ k} {a [ δ ] refl} {meet δ k} τ
    {σ ∘ δ ∘ τ} {face (δ ∘ τ) (k [ τ ]I)} {face (δ ∘ τ) (k [ τ ]I) [ pI ]I} {refl} {sides (δ ∘ τ) (k [ τ ]I)} {a [ δ ∘ τ ] refl} {meet (δ ∘ τ) (k [ τ ]I)}
    refl refl refl on-face refl (side[] (δ ∘ pI ∘ pF) (k [ pI ∘ pF ]I) (qI [ pF ]I) on-face (((τ ↑I) ∘ pF) ,F on-face)) refl refl

  -- At the finish nothing is left on the way.
  fill-finish : fill id finish ≡ compose C σ {r} {s} c u a b
  fill-finish = sym (moved C {σ} {r} {s} {c} {u} {a} {b} id {σ} {r} {r [ pI ]I} {refl} {sides id finish} {a} {meet id finish} refl refl c
    (trans (cong (_[ pF ]I) c) on-face) refl (sym (side-on (pI ∘ pF) finish (qI [ pF ]I) on-face on-face)) refl refl)

opaque
  unfolding Fill.side

  -- The way stays the same when the variables are replaced first.
  fill-moved : {A : Ty Γ i} (C : Composition A) (σ : Sub Δ Γ) {r : Int Δ} {s : Int (Δ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pI ∘ pF ]T)) (a : Tm Δ (A [ σ ]T))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) (δ : Sub Θ Δ) {Ω : Con} (τ : Sub Ω Θ) (k : Int Ω) →
    Fill.fill C σ {r} {s} c u a b (δ ∘ τ) k ≡
      Fill.fill C (σ ∘ δ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ δ ↑I ↑F ] refl) (a [ δ ] refl) (cong (λ v → v [ δ ↑F ] refl) b) τ k
  fill-moved C σ c u a b δ τ k = refl
