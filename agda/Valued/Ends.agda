import Cubes.Decisions

module Valued.Ends (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Kan
open import Terms.Faces using (split-equal)
open import Terms.CarriedPaths using (Ends; ends-of; is-start; apart; Unchangingₑ)
import Terms.CarriedPaths
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Paths Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Splits Variables decisions
open import Valued.Covering Variables decisions

-- A type along a path, with its moves, and the two ends
record Endsᵛ (Γ : Conᵛ) (i : Nat) : Setω where
  constructor ends-ofᵛ
  field
    over : Kan (Γ ▷Iᵛ) i
    left : Tmᵛ Γ (type-of over [ ⟨ start ⟩Iᵛ ]ᵛᵀ)
    right : Tmᵛ Γ (type-of over [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
open Endsᵛ public

infixl 40 _[_]ₑᵛ
_[_]ₑᵛ : Endsᵛ Γᵛ i → Subᵛ Δᵛ Γᵛ → Endsᵛ Δᵛ i
Q [ σ ]ₑᵛ = ends-ofᵛ (over Q [ σ ↑Iᵛ ]ᴷᵛ) (left Q [ σ ]ᵛ refl) (right Q [ σ ]ᵛ refl)

Pathsᵛ : Endsᵛ Γᵛ i → Tyᵛ Γᵛ i
Pathsᵛ Q = Pathᵛ (type-of (over Q)) (left Q) (right Q)

plain-ends : Endsᵛ Γᵛ i → Ends ⌊ Γᵛ ⌋ i
plain-ends Q = ends-of ⌊ type-of (over Q) ⌋ᵀ ⌊ left Q ⌋ᵗ ⌊ right Q ⌋ᵗ

Unchangingₑᵛ : Endsᵛ (Γᵛ ▷Iᵛ) i → Int ⌊ Γᵛ ⌋ → Prop
Unchangingₑᵛ P r = P [ pFᵛ {r = r} ↑Iᵛ ]ₑᵛ ≡ω P [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start ]ₑᵛ

module _ {Δ : Conᵛ} {i : Nat} (Q : Endsᵛ Δ i) where
  at : Tmᵛ Δ (Pathsᵛ Q) → (k : Int ⌊ Δ ⌋) → Tmᵛ Δ (type-of (over Q) [ ⟨ k ⟩Iᵛ ]ᵛᵀ)
  at t k = pointᵛ {A = type-of (over Q)} {left Q} {right Q} t refl k refl

  place-type : {k l : Int ⌊ Δ ⌋} → k ≡ l → type-of (over Q) [ ⟨ k ⟩Iᵛ ]ᵛᵀ ≡ω type-of (over Q) [ ⟨ l ⟩Iᵛ ]ᵛᵀ
  place-type refl = refl

  at-start : (t : Tmᵛ Δ (Pathsᵛ Q)) {k : Int ⌊ Δ ⌋} (e : k ≡ start) → at t k ≡ω left Q [ idᵛ ]ᵛ place-type e
  at-start t refl = refl

  at-finish : (t : Tmᵛ Δ (Pathsᵛ Q)) {k : Int ⌊ Δ ⌋} (e : k ≡ finish) → at t k ≡ω right Q [ idᵛ ]ᵛ place-type e
  at-finish t refl = refl

-- What is given at the ends of a path
module _ {Δ : Conᵛ} {i : Nat} (Q : Endsᵛ Δ i) (k : Int ⌊ Δ ⌋) where
  private T = type-of (over Q) [ ⟨ k ⟩Iᵛ ]ᵛᵀ

  at-left : Tmᵛ (Δ ▷Fᵛ opposite k) (T [ pFᵛ {r = opposite k} ]ᵛᵀ)
  at-left = left Q [ pFᵛ {r = opposite k} ]ᵛ place-type (Q [ pFᵛ {r = opposite k} ]ₑᵛ) (is-start {k = k [ pF ]I} on-face)

  at-right : Tmᵛ (Δ ▷Fᵛ k) (T [ pFᵛ {r = k} ]ᵛᵀ)
  at-right = right Q [ pFᵛ {r = k} ]ᵛ place-type (Q [ pFᵛ {r = k} ]ₑᵛ) (on-face {r = k})

  ends-agree : Agreeᵛ {A = T} {opposite k} {k} at-left at-right
  ends-agree = nowhere-terms (trans (sym (cong (_[ pF ]I) (is-start {k = k [ pF ]I} on-face))) on-face) _ _

  opaque
    ends : at-ends k ≡ finish → Tmᵛ Δ T
    ends h = splitᵛ {A = T} {r = opposite k} {k} (ends-cover h) at-left at-right ends-agree refl

    ends-left : (h : at-ends k ≡ finish) (f : opposite k ≡ finish) → ends h ≡ω at-left [ _,Fᵛ_ {r = opposite k} idᵛ f ]ᵛ refl
    ends-left h f = split-firstᵛ {A = T} {r = opposite k} {k} {ends-cover h} {at-left} {at-right} {ends-agree} {refl} f

    ends-right : (h : at-ends k ≡ finish) (f : k ≡ finish) → ends h ≡ω at-right [ _,Fᵛ_ {r = k} idᵛ f ]ᵛ refl
    ends-right h f = split-secondᵛ {A = T} {r = opposite k} {k} {ends-cover h} {at-left} {at-right} {ends-agree} {refl} f

opaque
  unfolding ends Terms.CarriedPaths.ends
  ends[] : (Q : Endsᵛ Δᵛ i) (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) (σ : Subᵛ Θᵛ Δᵛ) → ends Q k h [ σ ]ᵛ refl ≡ω ends (Q [ σ ]ₑᵛ) (k [ ⌊ σ ⌋ˢ ]I) (cong (_[ ⌊ σ ⌋ˢ ]I) h)
  ends[] Q k h σ = refl

  syn-ends : (Q : Endsᵛ Δᵛ i) (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → ⌊ ends Q k h ⌋ᵗ ≡ Terms.CarriedPaths.ends (plain-ends Q) k h
  syn-ends Q k h = refl

-- A path is at its ends what is given there.
same-ends : (Q : Endsᵛ Δᵛ i) (t : Tmᵛ Δᵛ (Pathsᵛ Q)) (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → at Q t k ≡ω ends Q k h
same-ends Q t k h = on-both-terms {A = type-of (over Q) [ ⟨ k ⟩Iᵛ ]ᵛᵀ} {r = opposite k} {k} (ends-cover h)
  (transω (at-start (Q [ pₗ ]ₑᵛ) (t [ pₗ ]ᵛ refl) (is-start {k = k [ pF ]I} on-face)) (symω (transω (ends[] Q k h pₗ) (ends-left (Q [ pₗ ]ₑᵛ) (k [ pF ]I) (cong (_[ pF ]I) h) on-face))))
  (transω (at-finish (Q [ pᵣ ]ₑᵛ) (t [ pᵣ ]ᵛ refl) on-face) (symω (transω (ends[] Q k h pᵣ) (ends-right (Q [ pᵣ ]ₑᵛ) (k [ pF ]I) (cong (_[ pF ]I) h) on-face))))
  where
  pₗ = pFᵛ {r = opposite k}
  pᵣ = pFᵛ {r = k}

-- A path given on a face, and its ends, at the place k
module _ {Δ : Conᵛ} {i : Nat} (Q : Endsᵛ Δ i) (r : Int ⌊ Δ ⌋) (t : Tmᵛ (Δ ▷Fᵛ r) (Pathsᵛ Q [ pFᵛ {r = r} ]ᵛᵀ)) (k : Int ⌊ Δ ⌋) where
  private
    T = type-of (over Q) [ ⟨ k ⟩Iᵛ ]ᵛᵀ
    ending = at-ends k

  on-path : Tmᵛ (Δ ▷Fᵛ r) (T [ pFᵛ {r = r} ]ᵛᵀ)
  on-path = at (Q [ pFᵛ {r = r} ]ₑᵛ) t (k [ pF ]I)

  on-ends : Tmᵛ (Δ ▷Fᵛ ending) (T [ pFᵛ {r = ending} ]ᵛᵀ)
  on-ends = ends (Q [ pFᵛ {r = ending} ]ₑᵛ) (k [ pF ]I) on-face

  agree : Agreeᵛ {A = T} {r} {ending} on-path on-ends
  agree = transω (same-ends (Q [ pFᵛ {r = r} ∘ᵛ pFᵛ {r = ending [ pF ]I} ]ₑᵛ) (t [ pFᵛ {r = ending [ pF ]I} ]ᵛ refl) (k [ pF ∘ pF ]I) on-face)
    (symω (ends[] (Q [ pFᵛ {r = ending} ]ₑᵛ) (k [ pF ]I) on-face (secondᵛ {r = r} {ending})))

  opaque
    side : or-ends r k ≡ finish → Tmᵛ Δ T
    side h = splitᵛ {A = T} {r = r} {ending} (or-cover h) on-path on-ends agree refl

    side-path : (h : or-ends r k ≡ finish) (f : r ≡ finish) → side h ≡ω at Q (t [ _,Fᵛ_ {r = r} idᵛ f ]ᵛ refl) k
    side-path h f = split-firstᵛ {A = T} {r = r} {ending} {or-cover h} {on-path} {on-ends} {agree} {refl} f

    side-ends : (h : or-ends r k ≡ finish) (f : ending ≡ finish) → side h ≡ω ends Q k f
    side-ends h f = transω (split-secondᵛ {A = T} {r = r} {ending} {or-cover h} {on-path} {on-ends} {agree} {refl} f) (ends[] (Q [ pFᵛ {r = ending} ]ₑᵛ) (k [ pF ]I) on-face (_,Fᵛ_ {r = ending} idᵛ f))

same-split : {A : Tyᵛ Γᵛ i} {r s : Int ⌊ Γᵛ ⌋} {h : r ∪ s ≡ finish} {t t' : Tmᵛ (Γᵛ ▷Fᵛ r) (A [ pFᵛ {r = r} ]ᵛᵀ)} {u u' : Tmᵛ (Γᵛ ▷Fᵛ s) (A [ pFᵛ {r = s} ]ᵛᵀ)} (a : Agreeᵛ {A = A} {r} {s} t u) (b : Agreeᵛ {A = A} {r} {s} t' u') →
  t ≡ω t' → u ≡ω u' → splitᵛ {A = A} {r = r} {s} h t u a refl ≡ω splitᵛ {A = A} {r = r} {s} h t' u' b refl
same-split a b refl refl = refl

opaque
  unfolding side Terms.CarriedPaths.side
  side[] : (Q : Endsᵛ Δᵛ i) (r : Int ⌊ Δᵛ ⌋) (t : Tmᵛ (Δᵛ ▷Fᵛ r) (Pathsᵛ Q [ pFᵛ {r = r} ]ᵛᵀ)) (k : Int ⌊ Δᵛ ⌋) (h : or-ends r k ≡ finish) (σ : Subᵛ Θᵛ Δᵛ) →
    side Q r t k h [ σ ]ᵛ refl ≡ω side (Q [ σ ]ₑᵛ) (r [ ⌊ σ ⌋ˢ ]I) (t [ _↑Fᵛ {r = r} σ ]ᵛ refl) (k [ ⌊ σ ⌋ˢ ]I) (cong (_[ ⌊ σ ⌋ˢ ]I) h)
  side[] Q r t k h σ = same-split {A = type-of (over Q) [ ⟨ k ⟩Iᵛ ∘ᵛ σ ]ᵛᵀ} {r [ ⌊ σ ⌋ˢ ]I} {at-ends (k [ ⌊ σ ⌋ˢ ]I)} _ (agree (Q [ σ ]ₑᵛ) (r [ ⌊ σ ⌋ˢ ]I) (t [ _↑Fᵛ {r = r} σ ]ᵛ refl) (k [ ⌊ σ ⌋ˢ ]I))
    refl (ends[] (Q [ pFᵛ {r = at-ends k} ]ₑᵛ) (k [ pF ]I) on-face (_↑Fᵛ {r = at-ends k} σ))

  syn-side : (Q : Endsᵛ Δᵛ i) (r : Int ⌊ Δᵛ ⌋) (t : Tmᵛ (Δᵛ ▷Fᵛ r) (Pathsᵛ Q [ pFᵛ {r = r} ]ᵛᵀ)) (k : Int ⌊ Δᵛ ⌋) (h : or-ends r k ≡ finish) →
    ⌊ side Q r t k h ⌋ᵗ ≡ Terms.CarriedPaths.side (plain-ends Q) r ⌊ t ⌋ᵗ k h
  syn-side Q r t k h = split-equal {A = ⌊ type-of (over Q) ⌋ᵀ [ ⟨ k ⟩I ]T} {r} {at-ends k} {b = Terms.CarriedPaths.agree (plain-ends Q) r ⌊ t ⌋ᵗ k} refl (syn-ends (Q [ pFᵛ {r = at-ends k} ]ₑᵛ) (k [ pF ]I) on-face)

-- A path that is the given one on the face is the side everywhere on the faces.
same-side : (Q : Endsᵛ Δᵛ i) (r : Int ⌊ Δᵛ ⌋) (t : Tmᵛ (Δᵛ ▷Fᵛ r) (Pathsᵛ Q [ pFᵛ {r = r} ]ᵛᵀ)) (a : Tmᵛ Δᵛ (Pathsᵛ Q)) (k : Int ⌊ Δᵛ ⌋) (h : or-ends r k ≡ finish) → a [ pFᵛ {r = r} ]ᵛ refl ≡ω t → at Q a k ≡ω side Q r t k h
same-side Q r t a k h e = on-both-terms {A = type-of (over Q) [ ⟨ k ⟩Iᵛ ]ᵛᵀ} {r = r} {at-ends k} (or-cover h)
  (transω (congω (λ v → at (Q [ p₁ ]ₑᵛ) v (k [ pF ]I)) e) (symω (transω (side[] Q r t k h p₁) (side-path (Q [ p₁ ]ₑᵛ) (r [ pF ]I) (t [ _↑Fᵛ {r = r} p₁ ]ᵛ refl) (k [ pF ]I) (cong (_[ pF ]I) h) on-face))))
  (transω (same-ends (Q [ p₂ ]ₑᵛ) (a [ p₂ ]ᵛ refl) (k [ pF ]I) on-face) (symω (transω (side[] Q r t k h p₂) (side-ends (Q [ p₂ ]ₑᵛ) (r [ pF ]I) (t [ _↑Fᵛ {r = r} p₂ ]ᵛ refl) (k [ pF ]I) (cong (_[ pF ]I) h) on-face))))
  where
  p₁ = pFᵛ {r = r}
  p₂ = pFᵛ {r = at-ends k}
