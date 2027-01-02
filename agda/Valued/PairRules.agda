import Cubes.Decisions

module Valued.PairRules (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Cubes Variables
open import Valued.Operations Variables
open import Valued.Packing Variables
open import Valued.Terms Variables
open import Valued.Points Variables decisions
open import Valued.Kept Variables decisions
open import Valued.Computed Variables decisions
open import Valued.Families Variables
open import Valued.OverCubes Variables decisions
open import Valued.FamilyLines Variables decisions
open import Valued.PairFamilies Variables
open import Valued.PairType Variables decisions
open import Valued.PairCarry Variables decisions
open import Valued.PairJoin Variables decisions

-- Transport and composition of pairs are what the rules say.
over-cube-Σ : {F : Familyᵛ (yoᵛ Ψ ▷Iᵛ) i} (F₀ : Familyᵛ (yoᵛ (Ψ +)) i) → F ≡ω F₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᶠ → (r : Int (cube Ψ)) (k : Unchangingᵛ (Σᴷ F) r) (c : Unchangingᶠ F r) (t : Tmᵛ (yoᵛ Ψ) (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Σᴷ F) r k t refl ≡ω carryᴾ F r c t
over-cube-Σ {Ψ = Ψ} F₀ refl r k c t = transp-by (Σᴷ F₀) (pair-operations F₀) (pair-moves F₀) Ψ id r (reached-lines F₀ r c) k t
transp-Σᵛ : (F : Familyᵛ (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Σᴷ F) r) (c : Unchangingᶠ F r) (t : Tmᵛ Γᵛ (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → transpᵛ (Σᴷ F) r k t refl ≡ω carryᴾ F r c t
transp-Σᵛ F r k c t = transp-everywhere (Σᴷ F) r k t (carryᴾ F r c t) (carryᴾ-syn F r c t (syn-unchanging {A = Σᴷ F} {r} k)) λ Ψ σ →
  transω (over-cube-Σ (F [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ᶠ) (congω (λ τ → F [ (σ ↑Iᵛ) ∘ᵛ τ ]ᶠ) (line-same Ψ)) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = Σᴷ F} {r} k σ) (moved-family {F = F} {r} c σ) (t [ σ ]ᵛ refl))
    (symω (carryᴾ-moved F r c t σ))
compose-over-cube-Σ : {G : Familyᵛ (yoᵛ Ψ) i} {Φ : Cube} (F : Familyᵛ (yoᵛ Φ) i) (ρ : Ψ ⇒ Φ) → G ≡ω F [ onᵛ ρ ]ᶠ → {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (Pairsᵛ G [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) (Pairsᵛ G)) (b : Starts (Σᴷ G) {r} {s} c u a) →
  compᵛ (Σᴷ G) {r} {s} c u a b refl ≡ω joinᴾ G {r} {s} c u a b
compose-over-cube-Σ F ρ refl {r} {s} c u a b = comp-by (Σᴷ F) (pair-operations F) (pair-moves F) ρ {r} {s} c u a b

comp-Σᵛ : (F : Familyᵛ Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Pairsᵛ F [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (Pairsᵛ F)) (b : Starts (Σᴷ F) {r} {s} c u a) →
  compᵛ (Σᴷ F) {r} {s} c u a b refl ≡ω joinᴾ F {r} {s} c u a b
comp-Σᵛ F {r} {s} c u a b = equal-over-cubes _ _ (sym (joinᴾ-syn F {r} {s} c u a b (same-terms b))) λ Ψ σ →
  transω (compose-over-cube-Σ {G = F [ σ ]ᶠ} (F [ σ ]ᶠ) id refl {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b))
    (symω (transω (joinᴾ-moved F {r} {s} c u a b σ) (symω (joinᴾ-is (F [ σ ]ᶠ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)))))
