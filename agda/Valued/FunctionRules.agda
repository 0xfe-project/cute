open import Cubes.Decisions

module Valued.FunctionRules (decisions : Decisions) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves
open import Valued.Joins
open import Valued.Cubes
open import Valued.Operations
open import Valued.Packing
open import Valued.Terms
open import Valued.Points decisions
open import Valued.Kept decisions
open import Valued.Computed decisions
open import Valued.Families
open import Valued.OverCubes decisions
open import Valued.FamilyLines decisions
open import Valued.FunctionType decisions
open import Valued.FunctionCarry decisions
open import Valued.FunctionJoin

-- Transport and composition of functions are what the rules say.
over-cube-Π : {F : Familyᵛ (yoᵛ Ψ ▷Iᵛ) i} (F₀ : Familyᵛ (yoᵛ (Ψ +)) i) → F ≡ω F₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᶠ → (r : Int (cube Ψ)) (k : Unchangingᵛ (Πᴷ F) r) (c : Unchangingᶠ F r) (t : Tmᵛ (yoᵛ Ψ) (Functionsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Πᴷ F) r k t refl ≡ω carryᶠ F r c t
over-cube-Π {Ψ = Ψ} F₀ refl r k c t = transp-by (Πᴷ F₀) (function-operations F₀) (function-moves F₀) Ψ id r (reached-lines F₀ r c) k t
transp-Πᵛ : (F : Familyᵛ (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Πᴷ F) r) (c : Unchangingᶠ F r) (t : Tmᵛ Γᵛ (Functionsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → transpᵛ (Πᴷ F) r k t refl ≡ω carryᶠ F r c t
transp-Πᵛ F r k c t = transp-everywhere (Πᴷ F) r k t (carryᶠ F r c t) (carry-syn F r c t (syn-unchanging {A = Πᴷ F} {r} k)) λ Ψ σ →
  transω (over-cube-Π (F [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ᶠ) (congω (λ τ → F [ (σ ↑Iᵛ) ∘ᵛ τ ]ᶠ) (line-same Ψ)) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = Πᴷ F} {r} k σ) (moved-family {F = F} {r} c σ) (t [ σ ]ᵛ refl))
    (symω (carry-moved F r c t σ))
compose-over-cube-Π : {G : Familyᵛ (yoᵛ Ψ) i} {Φ : Cube} (F : Familyᵛ (yoᵛ Φ) i) (ρ : Ψ ⇒ Φ) → G ≡ω F [ onᵛ ρ ]ᶠ → {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (Functionsᵛ G [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) (Functionsᵛ G)) (b : Starts (Πᴷ G) {r} {s} c u a) →
  compᵛ (Πᴷ G) {r} {s} c u a b refl ≡ω joinᶠ G {r} {s} c u a b
compose-over-cube-Π F ρ refl {r} {s} c u a b = comp-by (Πᴷ F) (function-operations F) (function-moves F) ρ {r} {s} c u a b

comp-Πᵛ : (F : Familyᵛ Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Functionsᵛ F [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (Functionsᵛ F)) (b : Starts (Πᴷ F) {r} {s} c u a) →
  compᵛ (Πᴷ F) {r} {s} c u a b refl ≡ω joinᶠ F {r} {s} c u a b
comp-Πᵛ F {r} {s} c u a b = equal-over-cubes _ _ (sym (join-syn F {r} {s} c u a b (same-terms b))) λ Ψ σ →
  transω (compose-over-cube-Π {G = F [ σ ]ᶠ} (F [ σ ]ᶠ) id refl {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b))
    (symω (join-movedᶠ F {r} {s} c u a b σ (moved-terms (_↑Fᵛ {r = r} σ) b)))
