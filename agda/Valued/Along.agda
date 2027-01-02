import Cubes.Decisions

module Valued.Along (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
import Terms.Along
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Covering Variables decisions

-- Sides and a base in types that change along a line, together with their values
module Alongᵛ {Γ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where

  rest : Kan (Γ ▷Iᵛ ▷Fᵛ s ▷Iᵛ) i
  rest = L [ (pIᵛ ∘ᵛ pFᵛ {r = s} ∘ᵛ pIᵛ) ,Iᵛ (qI [ pF ∘ pI ]I ∪ qI) ]ᴷᵛ

  rest-unchanging : Unchangingᵛ rest (qI [ pF ]I)
  rest-unchanging = transω (at-finish qI) (symω (at-finish start))
    where
    way : Subᵛ (Γ ▷Iᵛ ▷Fᵛ s ▷Fᵛ qI [ pF ]I ▷Iᵛ) Γ
    way = pIᵛ ∘ᵛ pFᵛ {r = s} ∘ᵛ pFᵛ {r = qI [ pF ]I} ∘ᵛ pIᵛ
    at-finish : (k : Int _) → L [ way ,Iᵛ (qI [ pF ∘ pF ∘ pI ]I ∪ k) ]ᴷᵛ ≡ω L [ way ,Iᵛ finish ]ᴷᵛ
    at-finish k = congω₀ (λ l → L [ way ,Iᵛ (l [ pI ]I ∪ k) ]ᴷᵛ) {qI [ pF ∘ pF ]I} {finish} (on-face {r = qI [ pF ]I})

  arrived : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ ⟨ finish ⟩Iᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)
  arrived = transpᵛ rest (qI [ pF ]I) rest-unchanging (u [ idᵛ ]ᵛ congω (type-of L [_]ᵛᵀ) (from-partsᵛ (pFᵛ {r = s}))) refl

  arrived-base : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
  arrived-base = transpᵛ L start (unchanging-nowhereᵛ {A = L}) a refl

  meet : Starts (L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) {r} {s} c arrived arrived-base
  meet = congω (λ v → transpᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ}) v refl) b

  opaque
    composed : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    composed = compᵛ (L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) {r} {s} c arrived arrived-base meet refl

    composed-reached : (f : r ≡ finish) → composed ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
    composed-reached f = transω (comp-reachedᵛ {A = L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ} {r} {s} f) (transp-reachedᵛ {A = rest [ sides-finishᵛ {r = r} {s} c f ↑Iᵛ ]ᴷᵛ} refl)

module _ {Γ Δ : Conᵛ} (L : Kan (Γ ▷Iᵛ) i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where

  opaque
    unfolding Alongᵛ.composed

    syn-along : ⌊ Alongᵛ.composed L {r} {s} c u a b ⌋ᵗ ≡ Terms.Along.Along.composed ⌊ type-of L ⌋ᵀ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)
    syn-along = refl

    along-moved : (σ : Subᵛ Δ Γ) → Alongᵛ.composed L {r} {s} c u a b [ σ ]ᵛ refl ≡ω
      Alongᵛ.composed (L [ σ ↑Iᵛ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
    along-moved σ = refl
