import Cubes.Decisions

module Valued.MarkedRules (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Valued.Terms Variables
open import Valued.Kept Variables decisions
open import Valued.Computed Variables decisions
open import Valued.OverCubes Variables decisions
open import Syntax.MarkedOperations
open import Valued.Lines Variables decisions
open import Valued.Marked Variables
open import Valued.MarkedType Variables decisions
open import Valued.RaisedRules Variables decisions using (reached-type)

private variable
  m : Nat

-- Elements of a marked type are carried and composed as elements of the type itself.
carry-marked : (A : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) → Unchangingᵛ A r → Tmᵛ Γᵛ (Markedᵛ m (type-of A) [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Tmᵛ Γᵛ (Markedᵛ m (type-of A) [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
carry-marked A r c t = markᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ A r c (unmarkedᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ) t) refl) refl

over-cube-Marked : {A : Kan (yoᵛ Ψ ▷Iᵛ) i} (A₀ : Kan (yoᵛ (Ψ +)) i) → A ≡ω A₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ → (r : Int (cube Ψ)) (k : Unchangingᵛ (Markedᴷ m A) r) (c : Unchangingᵛ A r) (t : Tmᵛ (yoᵛ Ψ) (Markedᵛ m (type-of A) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Markedᴷ m A) r k t refl ≡ω carry-marked A r c t
over-cube-Marked {Ψ = Ψ} A₀ refl r k c t = transp-by (Markedᴷ _ A₀) (marked-operations _ A₀) (marked-moves A₀) Ψ id r (reached-type A₀ r c) k t

transp-Markedᵛ : (A : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Markedᴷ m A) r) (c : Unchangingᵛ A r) (t : Tmᵛ Γᵛ (Markedᵛ m (type-of A) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → transpᵛ (Markedᴷ m A) r k t refl ≡ω carry-marked A r c t
transp-Markedᵛ A r k c t = transp-everywhere (Markedᴷ _ A) r k t (carry-marked A r c t) (sym (transp-Marked ⌊ type-of A ⌋ᵀ r (syn-unchanging {A = Markedᴷ _ A} {r} k) (syn-unchanging {A = A} {r} c) ⌊ t ⌋ᵗ)) λ Ψ σ →
  over-cube-Marked (A [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ᴷᵛ) (congω (λ τ → A [ (σ ↑Iᵛ) ∘ᵛ τ ]ᴷᵛ) (line-same Ψ)) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = Markedᴷ _ A} {r} k σ) (moved-types {A = A} {r} c σ) (t [ σ ]ᵛ refl)

compose-marked : (A : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Markedᵛ m (type-of A) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (Markedᵛ m (type-of A))) → Starts (Markedᴷ m A) {r} {s} c u a → Tmᵛ Γᵛ (Markedᵛ m (type-of A))
compose-marked A {r} {s} c u a b = markᵛ {A = type-of A} (compᵛ A {r} {s} c (unmarkedᵛ (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) u) (unmarkedᵛ (type-of A) a) (congω (unmarkedᵛ (type-of A [ pFᵛ {r = r} ]ᵛᵀ)) b) refl) refl

compose-over-cube-Marked : {G : Kan (yoᵛ Ψ) i} {Φ : Cube} (A : Kan (yoᵛ Φ) i) (ρ : Ψ ⇒ Φ) → G ≡ω A [ onᵛ ρ ]ᴷᵛ → {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (Markedᵛ m (type-of G) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) (Markedᵛ m (type-of G))) (b : Starts (Markedᴷ m G) {r} {s} c u a) →
  compᵛ (Markedᴷ m G) {r} {s} c u a b refl ≡ω compose-marked G {r} {s} c u a b
compose-over-cube-Marked A ρ refl {r} {s} c u a b = comp-by (Markedᴷ _ A) (marked-operations _ A) (marked-moves A) ρ {r} {s} c u a b

comp-Markedᵛ : (A : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Markedᵛ m (type-of A) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (Markedᵛ m (type-of A))) (b : Starts (Markedᴷ m A) {r} {s} c u a) →
  compᵛ (Markedᴷ m A) {r} {s} c u a b refl ≡ω compose-marked A {r} {s} c u a b
comp-Markedᵛ A {r} {s} c u a b = equal-over-cubes _ _ (comp-Marked ⌊ type-of A ⌋ᵀ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)) λ Ψ σ →
  compose-over-cube-Marked {G = A [ σ ]ᴷᵛ} (A [ σ ]ᴷᵛ) id refl {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
