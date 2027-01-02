import Cubes.Decisions

module Valued.Grounded (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.TwoFaces using (Problem; comp₂; module Two-faces)
open import Terms.Grounded using (nowhere; gcomp; ground-problem)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Covering Variables decisions using (nowhere-terms)
open import Valued.TwoFaces Variables decisions

module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) where
  private T = type-of A

  ground-problemᵛ : (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (T [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ T) → Starts A {r} {s} c u a → Problemᵛ A {r} {s} c (opposite r) u (a [ pFᵛ {r = opposite r} ∘ᵛ pIᵛ ]ᵛ refl) a
  ground-problemᵛ u a b = problemᵛ b refl λ σ f g → nowhere-terms (nowhere {r = r [ pI ∘ ⌊ σ ⌋ˢ ]I} (trans (sym (cong (_[ ⌊ σ ⌋ˢ ]I) c)) f) g) _ _

  opaque
    gcompᵛ : (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (T [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ T) → Starts A {r} {s} c u a → Tmᵛ Γ T
    gcompᵛ u a b = comp₂ᵛ A {r} {s} c (opposite r) u (a [ pFᵛ {r = opposite r} ∘ᵛ pIᵛ ]ᵛ refl) a (ground-problemᵛ u a b)

    gcompᵛ-is : (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (T [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ T) (b : Starts A {r} {s} c u a) →
      gcompᵛ u a b ≡ω comp₂ᵛ A {r} {s} c (opposite r) u (a [ pFᵛ {r = opposite r} ∘ᵛ pIᵛ ]ᵛ refl) a (ground-problemᵛ u a b)
    gcompᵛ-is u a b = refl

    gcomp-first : (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (T [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ T) (b : Starts A {r} {s} c u a) {Δ : Conᵛ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) →
      gcompᵛ u a b [ σ ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = s} (σ ,Iᵛ finish) (trans (cong (_[ ⌊ σ ⌋ˢ ,I finish ]I) c) f) ]ᵛ refl
    gcomp-first u a b σ f = comp₂-first A {r} {s} c (opposite r) u (a [ pFᵛ {r = opposite r} ∘ᵛ pIᵛ ]ᵛ refl) a (ground-problemᵛ u a b) σ f

    syn-gcomp : (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (T [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ T) (b : Starts A {r} {s} c u a) (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) →
      ⌊ gcompᵛ u a b ⌋ᵗ ≡ gcomp ⌊ T ⌋ᵀ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b'
    syn-gcomp u a b b' = syn-comp₂ A {r} {s} c (opposite r) u (a [ pFᵛ {r = opposite r} ∘ᵛ pIᵛ ]ᵛ refl) a (ground-problemᵛ u a b) (ground-problem ⌊ T ⌋ᵀ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b')

  same-gcomp : {u u' : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (T [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)} {a a' : Tmᵛ Γ T} → u ≡ω u' → a ≡ω a' → (b : Starts A {r} {s} c u a) (b' : Starts A {r} {s} c u' a') → gcompᵛ u a b ≡ω gcompᵛ u' a' b'
  same-gcomp refl refl b b' = refl

module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) (b : Starts A {r} {s} c u a) where
  gcomp-moved : {Δ : Conᵛ} (σ : Subᵛ Δ Γ) → gcompᵛ A {r} {s} c u a b [ σ ]ᵛ refl ≡ω
    gcompᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
  gcomp-moved σ = transω (moved-terms σ (gcompᵛ-is A {r} {s} c u a b)) (transω
    (comp₂-moved A {r} {s} c (opposite r) u (a [ pFᵛ {r = opposite r} ∘ᵛ pIᵛ ]ᵛ refl) a (ground-problemᵛ A {r} {s} c u a b) σ
      (ground-problemᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)))
    (symω (gcompᵛ-is (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b))))
