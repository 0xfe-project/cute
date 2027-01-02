import Cubes.Decisions

module Valued.PathSides (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Kan
import Terms.CarriedPaths
import Terms.PathSides
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Paths Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms; sides-startᵛ)
open import Valued.Ends Variables decisions

-- A path given by its place on each point, with the ends that it should have
along-ends : (Q : Endsᵛ Δᵛ i) (w : Tmᵛ (Δᵛ ▷Iᵛ) (type-of (over Q))) → ((k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends Q k h) → Tmᵛ Δᵛ (Pathsᵛ Q)
along-ends Q w e = alongᵛ {A = type-of (over Q)} {left Q} {right Q} w (transω (e start at-ends-start) (ends-left Q start at-ends-start refl)) (transω (e finish at-ends-finish) (ends-right Q finish at-ends-finish refl)) refl

-- Sides and a base that are paths, along a line of ends, looked at every place of the paths.
-- The first new place is the one on the paths, and the second is the one on the line.
module Path-sidesᵛ {Γ : Conᵛ} {i : Nat} (P : Endsᵛ (Γ ▷Iᵛ) i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Pathsᵛ P [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where

  past : Subᵛ (Γ ▷Iᵛ ▷Iᵛ) (Γ ▷Iᵛ)
  past = (pIᵛ ∘ᵛ pIᵛ) ,Iᵛ qI

  face : Int (⌊ Γ ⌋ ▷I)
  face = or-ends (r [ pI ]I) qI

  faces : Int (⌊ Γ ⌋ ▷I ▷I)
  faces = or-ends (s [ (pI ∘ pI) ,I qI ]I) (qI [ pI ]I)

  on-line : faces ≡ face [ pI ]I
  on-line = cong (λ v → or-ends (v [ (pI ∘ pI) ,I qI ]I) (qI [ pI ]I)) c

  line : Kan (Γ ▷Iᵛ ▷Iᵛ) i
  line = over P [ past ,Iᵛ (qI [ pI ]I) ]ᴷᵛ

  -- The side at a place of the line and a place of the path
  opaque
    side-at : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (k : Int ⌊ Δ ⌋) → or-ends (s [ ⌊ σ ⌋ˢ ]I) k ≡ finish → Tmᵛ Δ (type-of (over P) [ σ ,Iᵛ k ]ᵛᵀ)
    side-at σ k h = side (P [ σ ]ₑᵛ) (s [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = s} σ ]ᵛ refl) k h

    side-at-is : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (k : Int ⌊ Δ ⌋) (h : or-ends (s [ ⌊ σ ⌋ˢ ]I) k ≡ finish) → side-at σ k h ≡ω side (P [ σ ]ₑᵛ) (s [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = s} σ ]ᵛ refl) k h
    side-at-is σ k h = refl

    side-at[] : ∀ {Δ Θ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (k : Int ⌊ Δ ⌋) (h : or-ends (s [ ⌊ σ ⌋ˢ ]I) k ≡ finish) (δ : Subᵛ Θ Δ) → side-at σ k h [ δ ]ᵛ refl ≡ω side-at (σ ∘ᵛ δ) (k [ ⌊ δ ⌋ˢ ]I) (cong (_[ ⌊ δ ⌋ˢ ]I) h)
    side-at[] σ k h δ = side[] (P [ σ ]ₑᵛ) (s [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = s} σ ]ᵛ refl) k h δ

  opaque
    sides : Tmᵛ (Γ ▷Iᵛ ▷Iᵛ ▷Fᵛ faces) (type-of line [ pFᵛ {r = faces} ]ᵛᵀ)
    sides = side-at (past ∘ᵛ pFᵛ {r = faces}) (qI [ pI ∘ pF ]I) on-face

    sides-at : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ ▷Iᵛ)) (g : faces [ ⌊ σ ⌋ˢ ]I ≡ finish) → sides [ _,Fᵛ_ {r = faces} σ g ]ᵛ refl ≡ω side-at (past ∘ᵛ σ) (qI [ pI ∘ ⌊ σ ⌋ˢ ]I) g
    sides-at σ g = side-at[] (past ∘ᵛ pFᵛ {r = faces}) (qI [ pI ∘ pF ]I) on-face (_,Fᵛ_ {r = faces} σ g)

  base : Tmᵛ (Γ ▷Iᵛ) (type-of line [ ⟨ start ⟩Iᵛ ]ᵛᵀ)
  base = at (P [ ⟨ start ⟩Iᵛ ∘ᵛ pIᵛ ]ₑᵛ) (a [ pIᵛ ]ᵛ refl) qI

  begins : Subᵛ (Γ ▷Iᵛ ▷Fᵛ face) (Γ ▷Iᵛ ▷Iᵛ ▷Fᵛ faces)
  begins = sides-startᵛ {r = face} {faces} on-line

  starts-at : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (g : s [ ⌊ σ ⌋ˢ ,I start ]I ≡ finish) → a [ σ ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = s} (σ ,Iᵛ start) g ]ᵛ refl
  starts-at σ f g = moved-terms (_,Fᵛ_ {r = r} σ f) b

  starts-face : ∀ {Δ} (σ : Subᵛ Δ Γ) → a [ σ ∘ᵛ pFᵛ {r = s [ ⌊ σ ⌋ˢ ,I start ]I} ]ᵛ refl ≡ω u [ _↑Fᵛ {r = s} (σ ,Iᵛ start) ]ᵛ refl
  starts-face σ = starts-at (σ ∘ᵛ pFᵛ {r = s [ ⌊ σ ⌋ˢ ,I start ]I}) (trans (sym (cong (_[ (⌊ σ ⌋ˢ ∘ pF) ,I start ]I) c)) on-face) on-face

  base-at : ∀ {Δ} (σ : Subᵛ Δ Γ) (k : Int ⌊ Δ ⌋) (h : or-ends (s [ ⌊ σ ⌋ˢ ,I start ]I) k ≡ finish) → at (P [ σ ,Iᵛ start ]ₑᵛ) (a [ σ ]ᵛ refl) k ≡ω side-at (σ ,Iᵛ start) k h
  base-at σ k h = transω (same-side (P [ σ ,Iᵛ start ]ₑᵛ) (s [ ⌊ σ ⌋ˢ ,I start ]I) (u [ _↑Fᵛ {r = s} (σ ,Iᵛ start) ]ᵛ refl) (a [ σ ]ᵛ refl) k h (starts-face σ)) (symω (side-at-is (σ ,Iᵛ start) k h))

  meet : base [ pFᵛ {r = face} ]ᵛ refl ≡ω sides [ begins ]ᵛ refl
  meet = transω (base-at (pIᵛ ∘ᵛ pFᵛ {r = face}) (qI [ pF ]I) (cong (_[ ⌊ begins ⌋ˢ ]I) (on-face {r = faces})))
    (symω (sides-at (pFᵛ {r = face} ,Iᵛ start) (cong (_[ ⌊ begins ⌋ˢ ]I) (on-face {r = faces}))))

  -- What is composed at every place of the path is a path.
  module Result (w : Tmᵛ (Γ ▷Iᵛ) (type-of line [ ⟨ finish ⟩Iᵛ ]ᵛᵀ))
      (reached : ∀ {Δ} (τ : Subᵛ Δ (Γ ▷Iᵛ)) (f : face [ ⌊ τ ⌋ˢ ]I ≡ finish) (g : faces [ ⌊ τ ⌋ˢ ,I finish ]I ≡ finish) → w [ τ ]ᵛ refl ≡ω sides [ _,Fᵛ_ {r = faces} (τ ,Iᵛ finish) g ]ᵛ refl) where

    line-side : ∀ {Δ} (τ : Subᵛ Δ (Γ ▷Iᵛ)) (f : face [ ⌊ τ ⌋ˢ ]I ≡ finish) (g : faces [ ⌊ τ ⌋ˢ ,I finish ]I ≡ finish) → w [ τ ]ᵛ refl ≡ω side-at ((pIᵛ ∘ᵛ τ) ,Iᵛ finish) (qI [ ⌊ τ ⌋ˢ ]I) g
    line-side τ f g = transω (reached τ f g) (sides-at (τ ,Iᵛ finish) g)

    at-end : (k : Int ⌊ Γ ⌋) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends (P [ ⟨ finish ⟩Iᵛ ]ₑᵛ) k h
    at-end k h = transω (line-side ⟨ k ⟩Iᵛ (or-at-end r h) (or-at-end (s [ ⟨ finish ⟩I ]I) h)) (transω (side-at-is ⟨ finish ⟩Iᵛ k (or-at-end (s [ ⟨ finish ⟩I ]I) h))
      (side-ends (P [ ⟨ finish ⟩Iᵛ ]ₑᵛ) (s [ ⟨ finish ⟩I ]I) (u [ _↑Fᵛ {r = s} ⟨ finish ⟩Iᵛ ]ᵛ refl) k (or-at-end (s [ ⟨ finish ⟩I ]I) h) h))

    path : Tmᵛ Γ (Pathsᵛ P [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    path = along-ends (P [ ⟨ finish ⟩Iᵛ ]ₑᵛ) w at-end
