module Terms.CarriedPaths where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Paths
open import Terms.Faces

-- A type along a path, with the two ends
record Ends (Γ : Con) (i : Nat) : Set where
  constructor ends-of
  field
    over : Ty (Γ ▷I) i
    left : Tm Γ (over [ ⟨ start ⟩I ]T)
    right : Tm Γ (over [ ⟨ finish ⟩I ]T)
open Ends public

infixl 40 _[_]ₑ
_[_]ₑ : Ends Γ i → Sub Δ Γ → Ends Δ i
Q [ σ ]ₑ = ends-of (over Q [ σ ↑I ]T) (left Q [ σ ] refl) (right Q [ σ ] refl)

Paths-in : Ends Γ i → Ty Γ i
Paths-in Q = Path (over Q) (left Q) (right Q)

-- The ends stay the same along the line where r is reached.
Unchangingₑ : Ends (Γ ▷I) i → Int Γ → Prop
Unchangingₑ P r = P [ pF {r = r} ↑I ]ₑ ≡ P [ (pF {r = r} ∘ pI) ,I start ]ₑ

module _ {Δ : Con} {i : Nat} (Q : Ends Δ i) where
  at : Tm Δ (Paths-in Q) → (k : Int Δ) → Tm Δ (over Q [ ⟨ k ⟩I ]T)
  at t k = point {A = over Q} {left Q} {right Q} t refl k refl

  at-start : (t : Tm Δ (Paths-in Q)) {k : Int Δ} (e : k ≡ start) → at t k ≡ left Q [ id ] cong (λ k → over Q [ ⟨ k ⟩I ]T) e
  at-start t refl = refl

  at-finish : (t : Tm Δ (Paths-in Q)) {k : Int Δ} (e : k ≡ finish) → at t k ≡ right Q [ id ] cong (λ k → over Q [ ⟨ k ⟩I ]T) e
  at-finish t refl = refl

is-start : {k : Int Δ} → opposite k ≡ finish → k ≡ start
is-start = cong opposite

-- What is given at the ends of a path
module _ {Δ : Con} {i : Nat} (Q : Ends Δ i) (k : Int Δ) where
  at-left : Tm (Δ ▷F opposite k) (over Q [ ⟨ k ⟩I ∘ pF ]T)
  at-left = left Q [ pF ] cong (λ k → over Q [ pF ,I k ]T) (is-start {k = k [ pF ]I} on-face)

  at-right : Tm (Δ ▷F k) (over Q [ ⟨ k ⟩I ∘ pF ]T)
  at-right = right Q [ pF ] cong (λ k → over Q [ pF ,I k ]T) (on-face {r = k})

  apart : start {Δ ▷F opposite k ▷F k [ pF ]I} ≡ finish
  apart = trans (sym (cong (_[ pF ]I) (is-start {k = k [ pF ]I} on-face))) on-face

  opaque
    ends : at-ends k ≡ finish → Tm Δ (over Q [ ⟨ k ⟩I ]T)
    ends h = split {A = over Q [ ⟨ k ⟩I ]T} {opposite k} {k} (ends-cover h) at-left at-right (all-equal apart _ _) refl

    ends-left : (h : at-ends k ≡ finish) (f : opposite k ≡ finish) → ends h ≡ at-left [ id ,F f ] refl
    ends-left h f = split-first {A = over Q [ ⟨ k ⟩I ]T} {r = opposite k} {k} {ends-cover h} {at-left} {at-right} {all-equal apart _ _} {refl} f

    ends-right : (h : at-ends k ≡ finish) (f : k ≡ finish) → ends h ≡ at-right [ id ,F f ] refl
    ends-right h f = split-second {A = over Q [ ⟨ k ⟩I ]T} {r = opposite k} {k} {ends-cover h} {at-left} {at-right} {all-equal apart _ _} {refl} f

opaque
  unfolding ends
  ends[] : (Q : Ends Δ i) (k : Int Δ) (h : at-ends k ≡ finish) (σ : Sub Θ Δ) → ends Q k h [ σ ] refl ≡ ends (Q [ σ ]ₑ) (k [ σ ]I) (cong (_[ σ ]I) h)
  ends[] Q k h σ = refl

-- A path is at its ends what is given there.
same-ends : (Q : Ends Δ i) (t : Tm Δ (Paths-in Q)) (k : Int Δ) (h : at-ends k ≡ finish) → at Q t k ≡ ends Q k h
same-ends Q t k h = on-both {A = over Q [ ⟨ k ⟩I ]T} {opposite k} {k} (ends-cover h) _ _
  (trans (at-start (Q [ pF ]ₑ) (t [ pF ] refl) (is-start {k = k [ pF ]I} on-face)) (sym (trans (ends[] Q k h pF) (ends-left (Q [ pF ]ₑ) (k [ pF ]I) (cong (_[ pF ]I) h) on-face))))
  (trans (at-finish (Q [ pF ]ₑ) (t [ pF ] refl) on-face) (sym (trans (ends[] Q k h pF) (ends-right (Q [ pF ]ₑ) (k [ pF ]I) (cong (_[ pF ]I) h) on-face))))

-- A path given on a face, and its ends, at the place k
module _ {Δ : Con} {i : Nat} (Q : Ends Δ i) (r : Int Δ) (t : Tm (Δ ▷F r) (Paths-in Q [ pF ]T)) (k : Int Δ) where
  on-path : Tm (Δ ▷F r) (over Q [ ⟨ k ⟩I ∘ pF ]T)
  on-path = at (Q [ pF ]ₑ) t (k [ pF ]I)

  on-ends : Tm (Δ ▷F at-ends k) (over Q [ ⟨ k ⟩I ∘ pF ]T)
  on-ends = ends (Q [ pF ]ₑ) (k [ pF ]I) on-face

  agree : on-path [ pF ] refl ≡ on-ends [ second {r = r} {at-ends k} ] refl
  agree = trans (same-ends (Q [ pF ∘ pF ]ₑ) (t [ pF ] refl) (k [ pF ∘ pF ]I) on-face) (sym (ends[] (Q [ pF ]ₑ) (k [ pF ]I) on-face (second {r = r} {at-ends k})))

  opaque
    side : or-ends r k ≡ finish → Tm Δ (over Q [ ⟨ k ⟩I ]T)
    side h = split {A = over Q [ ⟨ k ⟩I ]T} {r} {at-ends k} (or-cover h) on-path on-ends agree refl

    side-path : (h : or-ends r k ≡ finish) (f : r ≡ finish) → side h ≡ at Q (t [ id ,F f ] refl) k
    side-path h f = split-first {A = over Q [ ⟨ k ⟩I ]T} {r = r} {at-ends k} {or-cover h} {on-path} {on-ends} {agree} {refl} f

    side-ends : (h : or-ends r k ≡ finish) (f : at-ends k ≡ finish) → side h ≡ ends Q k f
    side-ends h f = trans (split-second {A = over Q [ ⟨ k ⟩I ]T} {r = r} {at-ends k} {or-cover h} {on-path} {on-ends} {agree} {refl} f) (ends[] (Q [ pF ]ₑ) (k [ pF ]I) on-face (id ,F f))

opaque
  unfolding side
  side[] : (Q : Ends Δ i) (r : Int Δ) (t : Tm (Δ ▷F r) (Paths-in Q [ pF ]T)) (k : Int Δ) (h : or-ends r k ≡ finish) (σ : Sub Θ Δ) →
    side Q r t k h [ σ ] refl ≡ side (Q [ σ ]ₑ) (r [ σ ]I) (t [ σ ↑F ] refl) (k [ σ ]I) (cong (_[ σ ]I) h)
  side[] Q r t k h σ = split-equal {A = over Q [ ⟨ k ⟩I ∘ σ ]T} {r [ σ ]I} {at-ends (k [ σ ]I)} {b = agree (Q [ σ ]ₑ) (r [ σ ]I) (t [ σ ↑F ] refl) (k [ σ ]I)}
    refl (ends[] (Q [ pF ]ₑ) (k [ pF ]I) on-face (σ ↑F))

-- A path that is the given one on the face is the side everywhere on the faces.
same-side : (Q : Ends Δ i) (r : Int Δ) (t : Tm (Δ ▷F r) (Paths-in Q [ pF ]T)) (a : Tm Δ (Paths-in Q)) (k : Int Δ) (h : or-ends r k ≡ finish) → a [ pF {r = r} ] refl ≡ t → at Q a k ≡ side Q r t k h
same-side Q r t a k h e = on-both {A = over Q [ ⟨ k ⟩I ]T} {r} {at-ends k} (or-cover h) _ _
  (trans (cong (λ v → at (Q [ pF ]ₑ) v (k [ pF ]I)) e) (sym (trans (side[] Q r t k h pF) (side-path (Q [ pF ]ₑ) (r [ pF ]I) (t [ pF ↑F ] refl) (k [ pF ]I) (cong (_[ pF ]I) h) on-face))))
  (trans (same-ends (Q [ pF ]ₑ) (a [ pF ] refl) (k [ pF ]I) on-face) (sym (trans (side[] Q r t k h pF) (side-ends (Q [ pF ]ₑ) (r [ pF ]I) (t [ pF ↑F ] refl) (k [ pF ]I) (cong (_[ pF ]I) h) on-face))))
