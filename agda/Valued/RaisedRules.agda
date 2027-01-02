import Cubes.Decisions

module Valued.RaisedRules (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Syntax.RaisedOperations
open import Valued.Lines Variables decisions
open import Valued.Raised Variables
open import Valued.RaisedType Variables decisions

reached-type : (A : Kan (yoᵛ (Ψ +)) i) (r : Int (cube Ψ)) → Unchangingᵛ (A [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ) r → ∀ Φ (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → Same-typeᵛ A Φ (δ ↑I)
reached-type A r c Φ δ f = congω (_[ on-point {r = r} δ f ]ᴷᵛ) c

-- Elements of a raised type are carried and composed as elements of the type itself.
carry-raised : (A : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) → Unchangingᵛ A r → Tmᵛ Γᵛ (Upᵛ (type-of A) [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Tmᵛ Γᵛ (Upᵛ (type-of A) [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
carry-raised A r c t = raiseᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ A r c (downᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ) t) refl) refl

over-cube-Up : {A : Kan (yoᵛ Ψ ▷Iᵛ) i} (A₀ : Kan (yoᵛ (Ψ +)) i) → A ≡ω A₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ → (r : Int (cube Ψ)) (k : Unchangingᵛ (Upᴷ A) r) (c : Unchangingᵛ A r) (t : Tmᵛ (yoᵛ Ψ) (Upᵛ (type-of A) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Upᴷ A) r k t refl ≡ω carry-raised A r c t
over-cube-Up {Ψ = Ψ} A₀ refl r k c t = transp-by (Upᴷ A₀) (raised-operations A₀) (raised-moves A₀) Ψ id r (reached-type A₀ r c) k t

transp-Upᵛ : (A : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Upᴷ A) r) (c : Unchangingᵛ A r) (t : Tmᵛ Γᵛ (Upᵛ (type-of A) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → transpᵛ (Upᴷ A) r k t refl ≡ω carry-raised A r c t
transp-Upᵛ A r k c t = transp-everywhere (Upᴷ A) r k t (carry-raised A r c t) (sym (transp-Up ⌊ type-of A ⌋ᵀ r (syn-unchanging {A = Upᴷ A} {r} k) (syn-unchanging {A = A} {r} c) ⌊ t ⌋ᵗ)) λ Ψ σ →
  over-cube-Up (A [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ᴷᵛ) (congω (λ τ → A [ (σ ↑Iᵛ) ∘ᵛ τ ]ᴷᵛ) (line-same Ψ)) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = Upᴷ A} {r} k σ) (moved-types {A = A} {r} c σ) (t [ σ ]ᵛ refl)

compose-raised : (A : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Upᵛ (type-of A) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (Upᵛ (type-of A))) → Starts (Upᴷ A) {r} {s} c u a → Tmᵛ Γᵛ (Upᵛ (type-of A))
compose-raised A {r} {s} c u a b = raiseᵛ {A = type-of A} (compᵛ A {r} {s} c (downᵛ (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) u) (downᵛ (type-of A) a) (congω (downᵛ (type-of A [ pFᵛ {r = r} ]ᵛᵀ)) b) refl) refl

compose-over-cube-Up : {G : Kan (yoᵛ Ψ) i} {Φ : Cube} (A : Kan (yoᵛ Φ) i) (ρ : Ψ ⇒ Φ) → G ≡ω A [ onᵛ ρ ]ᴷᵛ → {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (Upᵛ (type-of G) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) (Upᵛ (type-of G))) (b : Starts (Upᴷ G) {r} {s} c u a) →
  compᵛ (Upᴷ G) {r} {s} c u a b refl ≡ω compose-raised G {r} {s} c u a b
compose-over-cube-Up A ρ refl {r} {s} c u a b = comp-by (Upᴷ A) (raised-operations A) (raised-moves A) ρ {r} {s} c u a b

comp-Upᵛ : (A : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Upᵛ (type-of A) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (Upᵛ (type-of A))) (b : Starts (Upᴷ A) {r} {s} c u a) →
  compᵛ (Upᴷ A) {r} {s} c u a b refl ≡ω compose-raised A {r} {s} c u a b
comp-Upᵛ A {r} {s} c u a b = equal-over-cubes _ _ (comp-Up ⌊ type-of A ⌋ᵀ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)) λ Ψ σ →
  compose-over-cube-Up {G = A [ σ ]ᴷᵛ} (A [ σ ]ᴷᵛ) id refl {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
