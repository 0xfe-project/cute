import Cubes.Decisions

module Valued.Fill (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
import Terms.Fill
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Splits Variables decisions
open import Valued.Covering Variables decisions

-- What a composition is on the way, together with its values
module Fillᵛ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A))
    (b : Starts A {r} {s} c u a) where
  private T = type-of A

  -- A side at a place, where the face is reached
  of-side : ∀ {Δ} (σ : Subᵛ Δ Γ) (k : Int ⌊ Δ ⌋) → r [ ⌊ σ ⌋ˢ ]I ≡ finish → Tmᵛ Δ (T [ σ ]ᵛᵀ)
  of-side σ k f = u [ _,Fᵛ_ {r = s} (σ ,Iᵛ k) (trans (cong (_[ ⌊ σ ⌋ˢ ,I k ]I) c) f) ]ᵛ refl

  side-start : ∀ {Δ} (σ : Subᵛ Δ Γ) (k : Int ⌊ Δ ⌋) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → k ≡ start → of-side σ k f ≡ω a [ σ ]ᵛ refl
  side-start σ k f refl = symω (moved-terms (_,Fᵛ_ {r = r} σ f) b)

  -- The sides up to the place k, at a place j on the way there
  module _ {Δ} (σ : Subᵛ Δ Γ) (k j : Int ⌊ Δ ⌋) where
    rᵒ : Int ⌊ Δ ⌋
    rᵒ = r [ ⌊ σ ⌋ˢ ]I

    on-sides : Tmᵛ (Δ ▷Fᵛ rᵒ) (T [ σ ∘ᵛ pFᵛ {r = rᵒ} ]ᵛᵀ)
    on-sides = of-side (σ ∘ᵛ pFᵛ {r = rᵒ}) ((k ∩ j) [ pF ]I) on-face

    off-sides : Tmᵛ (Δ ▷Fᵛ opposite k) (T [ σ ∘ᵛ pFᵛ {r = opposite k} ]ᵛᵀ)
    off-sides = a [ σ ∘ᵛ pFᵛ {r = opposite k} ]ᵛ refl

    agree : Agreeᵛ {A = T [ σ ]ᵛᵀ} {rᵒ} {opposite k} on-sides off-sides
    agree = side-start (σ ∘ᵛ pFᵛ {r = rᵒ} ∘ᵛ pFᵛ {r = opposite k [ pF ]I}) ((k ∩ j) [ pF ∘ pF ]I) (cong (_[ pF ]I) on-face) (cong (λ v → opposite v ∩ j [ pF ∘ pF ]I) (on-face {r = opposite (k [ pF ]I)}))

    opaque
      side : rᵒ ∪ opposite k ≡ finish → Tmᵛ Δ (T [ σ ]ᵛᵀ)
      side h = splitᵛ {A = T [ σ ]ᵛᵀ} {r = rᵒ} {opposite k} h on-sides off-sides agree refl

      side-on : (h : rᵒ ∪ opposite k ≡ finish) (f : rᵒ ≡ finish) → side h ≡ω of-side σ (k ∩ j) f
      side-on h f = split-firstᵛ {A = T [ σ ]ᵛᵀ} {r = rᵒ} {opposite k} {h} {on-sides} {off-sides} {agree} {refl} f

      side-off : (h : rᵒ ∪ opposite k ≡ finish) (f : opposite k ≡ finish) → side h ≡ω a [ σ ]ᵛ refl
      side-off h f = split-secondᵛ {A = T [ σ ]ᵛᵀ} {r = rᵒ} {opposite k} {h} {on-sides} {off-sides} {agree} {refl} f

  opaque
    unfolding side
    side[] : ∀ {Δ Θ} (σ : Subᵛ Δ Γ) (k j : Int ⌊ Δ ⌋) (h : r [ ⌊ σ ⌋ˢ ]I ∪ opposite k ≡ finish) (τ : Subᵛ Θ Δ) → side σ k j h [ τ ]ᵛ refl ≡ω side (σ ∘ᵛ τ) (k [ ⌊ τ ⌋ˢ ]I) (j [ ⌊ τ ⌋ˢ ]I) (cong (_[ ⌊ τ ⌋ˢ ]I) h)
    side[] σ k j h τ = refl

  side-begins : ∀ {Δ} (σ : Subᵛ Δ Γ) (k : Int ⌊ Δ ⌋) (h : r [ ⌊ σ ⌋ˢ ]I ∪ opposite k ≡ finish) → side σ k start h ≡ω a [ σ ]ᵛ refl
  side-begins σ k h = on-both-terms {A = T [ σ ]ᵛᵀ} {r = r [ ⌊ σ ⌋ˢ ]I} {opposite k} h
    (transω (side[] σ k start h (pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I})) (transω (side-on (σ ∘ᵛ pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I}) (k [ pF ]I) start (cong (_[ pF ]I) h) on-face) (side-start (σ ∘ᵛ pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I}) start on-face refl)))
    (transω (side[] σ k start h (pFᵛ {r = opposite k})) (side-off (σ ∘ᵛ pFᵛ {r = opposite k}) (k [ pF ]I) start (cong (_[ pF ]I) h) on-face))

  face : Int (⌊ Γ ⌋ ▷I)
  face = r [ pI ]I ∪ opposite qI

  way-sides : Tmᵛ (Γ ▷Iᵛ ▷Iᵛ ▷Fᵛ face [ pI ]I) (T [ pIᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = face [ pI ]I} ]ᵛᵀ)
  way-sides = side (pIᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = face [ pI ]I}) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face

  meet : Starts (A [ pIᵛ ]ᴷᵛ) {face} {face [ pI ]I} refl way-sides (a [ pIᵛ ]ᵛ refl)
  meet = symω (transω (side[] (pIᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = face [ pI ]I}) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face (sides-startᵛ {r = face} {face [ pI ]I} refl)) (side-begins (pIᵛ ∘ᵛ pFᵛ {r = face}) (qI [ pF ]I) on-face))

  way-term : Tmᵛ (Γ ▷Iᵛ) (T [ pIᵛ ]ᵛᵀ)
  way-term = compᵛ (A [ pIᵛ ]ᴷᵛ) {face} {face [ pI ]I} refl way-sides (a [ pIᵛ ]ᵛ refl) meet refl

  way-term-reached : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (h : face [ ⌊ σ ⌋ˢ ]I ≡ finish) → way-term [ σ ]ᵛ refl ≡ω side (pIᵛ ∘ᵛ σ) (qI [ ⌊ σ ⌋ˢ ]I) finish h
  way-term-reached σ h = transω (comp-reachedᵛ {A = A [ pIᵛ ∘ᵛ σ ]ᴷᵛ} {face [ ⌊ σ ⌋ˢ ]I} {face [ ⌊ σ ⌋ˢ ∘ pI ]I} {refl} {way-sides [ _↑Fᵛ {r = face [ pI ]I} (σ ↑Iᵛ) ]ᵛ refl} {a [ pIᵛ ∘ᵛ σ ]ᵛ refl} {moved-terms (_↑Fᵛ {r = face} σ) meet} h)
    (side[] (pIᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = face [ pI ]I}) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face (_,Fᵛ_ {r = face [ pI ]I} (σ ,Iᵛ finish) h))

  way-term-on : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (f : r [ pI ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → way-term [ σ ]ᵛ refl ≡ω of-side (pIᵛ ∘ᵛ σ) (qI [ ⌊ σ ⌋ˢ ]I) f
  way-term-on σ f = transω (way-term-reached σ (cong (_∪ opposite (qI [ ⌊ σ ⌋ˢ ]I)) f)) (side-on (pIᵛ ∘ᵛ σ) (qI [ ⌊ σ ⌋ˢ ]I) finish (cong (_∪ opposite (qI [ ⌊ σ ⌋ˢ ]I)) f) f)

  way-term-start : way-term [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω a
  way-term-start = transω (way-term-reached ⟨ start ⟩Iᵛ refl) (side-off idᵛ start finish refl refl)

  -- The way, known only by its laws
  opaque
    fill : Tmᵛ (Γ ▷Iᵛ) (T [ pIᵛ ]ᵛᵀ)
    fill = way-term

    fill-is : fill ≡ω way-term
    fill-is = refl

    fill-on : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (f : r [ pI ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → fill [ σ ]ᵛ refl ≡ω of-side (pIᵛ ∘ᵛ σ) (qI [ ⌊ σ ⌋ˢ ]I) f
    fill-on σ f = way-term-on σ f

    fill-start : fill [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω a
    fill-start = way-term-start

module _ {Γ : Conᵛ} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A))
    (b : Starts A {r} {s} c u a) where

  module Plain = Terms.Fill.Fill ⌊ type-of A ⌋ᵀ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)
  open Fillᵛ A {r} {s} c u a b using (side; side[]; way-sides; face; fill; fill-is; way-term; meet)

  opaque
    unfolding Fillᵛ.side Terms.Fill.Fill.side

    syn-side : ∀ {Θ} (σ : Subᵛ Θ Γ) (k j : Int ⌊ Θ ⌋) (h : r [ ⌊ σ ⌋ˢ ]I ∪ opposite k ≡ finish) → ⌊ side σ k j h ⌋ᵗ ≡ Plain.side ⌊ σ ⌋ˢ k j h
    syn-side σ k j h = refl

  syn-way : ⌊ way-term ⌋ᵗ ≡ Plain.way-term
  syn-way = same-comp (syn-side (pIᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = face [ pI ]I}) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face) (same-terms meet) Plain.meet
    where
    same-comp : ∀ {Γ i} {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u u' : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} → u ≡ u' → (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) (b' : a [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl) →
      comp {A = A} {r} {s} c u a b refl ≡ comp {A = A} {r} {s} c u' a b' refl
    same-comp refl b b' = refl

  syn-fill : ⌊ fill ⌋ᵗ ≡ Plain.fill
  syn-fill = trans (same-terms fill-is) (trans syn-way (sym Plain.fill-is))

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) where
    module After = Fillᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)

    opaque
      unfolding Fillᵛ.side

      side-moved : ∀ {Θ} (τ : Subᵛ Θ Δ) (k j : Int ⌊ Θ ⌋) (h : r [ ⌊ σ ⌋ˢ ∘ ⌊ τ ⌋ˢ ]I ∪ opposite k ≡ finish) → side (σ ∘ᵛ τ) k j h ≡ω After.side τ k j h
      side-moved τ k j h = refl

    way-moved : way-sides [ _↑Fᵛ {r = face [ pI ]I} (σ ↑Iᵛ ↑Iᵛ) ]ᵛ refl ≡ω After.way-sides
    way-moved = transω (side[] (pIᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = face [ pI ]I}) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face (_↑Fᵛ {r = face [ pI ]I} (σ ↑Iᵛ ↑Iᵛ)))
      (side-moved (pIᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = After.face [ pI ]I}) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face)

    term-moved : way-term [ σ ↑Iᵛ ]ᵛ refl ≡ω After.way-term
    term-moved = same-comp way-moved (moved-terms (_↑Fᵛ {r = face} (σ ↑Iᵛ)) meet) After.meet
      where
      same-comp : ∀ {Γ i} {A : Kan Γ i} {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} {c : s ≡ r [ pI ]I} {u u' : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)} {a : Tmᵛ Γ (type-of A)} → u ≡ω u' →
        (b : Starts A {r} {s} c u a) (b' : Starts A {r} {s} c u' a) → compᵛ A {r} {s} c u a b refl ≡ω compᵛ A {r} {s} c u' a b' refl
      same-comp refl b b' = refl

    fill-moved : fill [ σ ↑Iᵛ ]ᵛ refl ≡ω After.fill
    fill-moved = transω (moved-terms (σ ↑Iᵛ) fill-is) (transω term-moved (symω After.fill-is))
