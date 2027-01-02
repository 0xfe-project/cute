module Terms.PathSides where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Paths
open import Terms.CarriedPaths

-- A path given by its place on each point, with the ends that it should have
along-ends : (Q : Ends Δ i) (w : Tm (Δ ▷I) (over Q)) → ((k : Int Δ) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩I ] refl ≡ ends Q k h) → Tm Δ (Paths-in Q)
along-ends Q w e = along {A = over Q} {left Q} {right Q} w (trans (e start at-ends-start) (ends-left Q start at-ends-start refl)) (trans (e finish at-ends-finish) (ends-right Q finish at-ends-finish refl)) refl

-- Sides and a base that are paths, along a line of ends, looked at every place of the paths.
-- The first new place is the one on the paths, and the second is the one on the line.
module Path-sides {Γ : Con} {i : Nat} (P : Ends (Γ ▷I) i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Paths-in P [ pF ]T)) (a : Tm Γ (Paths-in P [ ⟨ start ⟩I ]T))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where

  past : Sub (Γ ▷I ▷I) (Γ ▷I)
  past = (pI ∘ pI) ,I qI

  face : Int (Γ ▷I)
  face = or-ends (r [ pI ]I) qI

  faces : Int (Γ ▷I ▷I)
  faces = or-ends (s [ past ]I) (qI [ pI ]I)

  on-line : faces ≡ face [ pI ]I
  on-line = cong (λ v → or-ends (v [ past ]I) (qI [ pI ]I)) c

  line : Ty (Γ ▷I ▷I) i
  line = over P [ past ,I qI [ pI ]I ]T

  -- The side at a place of the line and a place of the path
  opaque
    side-at : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (k : Int Δ) → or-ends (s [ σ ]I) k ≡ finish → Tm Δ (over P [ σ ,I k ]T)
    side-at σ k h = side (P [ σ ]ₑ) (s [ σ ]I) (u [ σ ↑F ] refl) k h

    side-at-is : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (k : Int Δ) (h : or-ends (s [ σ ]I) k ≡ finish) → side-at σ k h ≡ side (P [ σ ]ₑ) (s [ σ ]I) (u [ σ ↑F ] refl) k h
    side-at-is σ k h = refl

    side-at[] : ∀ {Δ Θ} (σ : Sub Δ (Γ ▷I)) (k : Int Δ) (h : or-ends (s [ σ ]I) k ≡ finish) (δ : Sub Θ Δ) → side-at σ k h [ δ ] refl ≡ side-at (σ ∘ δ) (k [ δ ]I) (cong (_[ δ ]I) h)
    side-at[] σ k h δ = side[] (P [ σ ]ₑ) (s [ σ ]I) (u [ σ ↑F ] refl) k h δ

  opaque
    sides : Tm (Γ ▷I ▷I ▷F faces) (line [ pF ]T)
    sides = side-at (past ∘ pF) (qI [ pI ∘ pF ]I) on-face

    sides-at : ∀ {Δ} (σ : Sub Δ (Γ ▷I ▷I)) (g : faces [ σ ]I ≡ finish) → sides [ σ ,F g ] refl ≡ side-at (past ∘ σ) (qI [ pI ∘ σ ]I) g
    sides-at σ g = side-at[] (past ∘ pF) (qI [ pI ∘ pF ]I) on-face (σ ,F g)

  base : Tm (Γ ▷I) (line [ ⟨ start ⟩I ]T)
  base = at (P [ ⟨ start ⟩I ∘ pI ]ₑ) (a [ pI ] refl) qI

  begins : Sub (Γ ▷I ▷F face) (Γ ▷I ▷I ▷F faces)
  begins = sides-start {r = face} on-line

  starts-face : ∀ {Δ} (σ : Sub Δ Γ) → a [ σ ∘ pF {r = s [ σ ,I start ]I} ] refl ≡ u [ (σ ,I start) ↑F ] refl
  starts-face σ = cong (λ v → v [ (σ ∘ pF) ,F trans (sym (cong (_[ (σ ∘ pF) ,I start ]I) c)) on-face ] refl) b

  base-at : ∀ {Δ} (σ : Sub Δ Γ) (k : Int Δ) (h : or-ends (s [ σ ,I start ]I) k ≡ finish) → at (P [ σ ,I start ]ₑ) (a [ σ ] refl) k ≡ side-at (σ ,I start) k h
  base-at σ k h = trans (same-side (P [ σ ,I start ]ₑ) (s [ σ ,I start ]I) (u [ (σ ,I start) ↑F ] refl) (a [ σ ] refl) k h (starts-face σ)) (sym (side-at-is (σ ,I start) k h))

  meet : base [ pF {r = face} ] refl ≡ sides [ begins ] refl
  meet = trans (base-at (pI ∘ pF) (qI [ pF ]I) (cong (_[ begins ]I) on-face)) (sym (sides-at (pF {r = face} ,I start) (cong (_[ begins ]I) on-face)))

  -- What is composed at every place of the path is a path.
  module Result (w : Tm (Γ ▷I) (line [ ⟨ finish ⟩I ]T)) (reached : ∀ {Δ} (τ : Sub Δ (Γ ▷I)) (f : face [ τ ]I ≡ finish) (g : faces [ τ ,I finish ]I ≡ finish) → w [ τ ] refl ≡ sides [ (τ ,I finish) ,F g ] refl) where

    line-side : ∀ {Δ} (τ : Sub Δ (Γ ▷I)) (f : face [ τ ]I ≡ finish) (g : faces [ τ ,I finish ]I ≡ finish) → w [ τ ] refl ≡ side-at ((pI ∘ τ) ,I finish) (qI [ τ ]I) g
    line-side τ f g = trans (reached τ f g) (sides-at (τ ,I finish) g)

    at-end : (k : Int Γ) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩I ] refl ≡ ends (P [ ⟨ finish ⟩I ]ₑ) k h
    at-end k h = trans (line-side ⟨ k ⟩I (or-at-end r h) (or-at-end (s [ ⟨ finish ⟩I ]I) h)) (trans (side-at-is ⟨ finish ⟩I k (or-at-end (s [ ⟨ finish ⟩I ]I) h)) (side-ends (P [ ⟨ finish ⟩I ]ₑ) (s [ ⟨ finish ⟩I ]I) (u [ ⟨ finish ⟩I ↑F ] refl) k (or-at-end (s [ ⟨ finish ⟩I ]I) h) h))

    path : Tm Γ (Paths-in P [ ⟨ finish ⟩I ]T)
    path = along-ends (P [ ⟨ finish ⟩I ]ₑ) w at-end
