open import Cubes.Decisions

module Valued.GluedRules (decisions : Decisions) where

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Syntax.Kan
open import Syntax.Glued
open import Cubes.Base
open import Cubes.Kan hiding (sides; reached)
open import Cubes.KanTypes
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves
open import Valued.Joins
open import Valued.Cubes
open import Valued.CubeLines
open import Valued.Operations
open import Valued.Packing
open import Valued.Points decisions
open import Valued.Lines decisions
open import Valued.Kept decisions
open import Valued.Packed decisions
open import Valued.SameMoves decisions
open import Valued.Gluings decisions
open import Valued.GluedType decisions
open import Valued.GluedSides decisions
open import Valued.GluedJoined decisions
open import Valued.GluedLine decisions
open import Valued.GluedMoves decisions
open import Valued.GluedOperations decisions
open import Valued.GluedOnTop decisions hiding (joined-there)
open import Valued.GluedKeeps decisions
open import Valued.Terms
open import Valued.Computed decisions
open import Valued.OverCubes decisions
open import Valued.GluedKan decisions
open import Valued.Equivalences decisions
open import Valued.GluedTypes decisions
open import Valued.GluedTransport decisions
open import Valued.Carryings decisions

-- Transport and composition in a glued type are what the rules say.

-- The types of a family of glued types, and how elements move along it
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (C : Carryingᵛ g) (D : Settled C) where
  opaque
    unfolding Gluedᴷ

    glued-moves-there : (σ : Subᵛ (yoᵛ Ψ) Γ) → movesᵛ (Gluedᴷ g C D [ σ ]ᴷᵛ) ≡ moves-from (glued-operations (g [ σ ]ᴳᵛ) (C [ σ ]ᶜʸ))
    glued-moves-there σ = trans (moves-pack (glued-packed (g [ σ ]ᴳᵛ) (C [ σ ]ᶜʸ) (D [ σ ]ᵈᵗ))) (glued-moves-is (g [ σ ]ᴳᵛ) (C [ σ ]ᶜʸ))

  -- If the glued type stays the same along a line with its operations, so do the types that it is glued from.
  glued-stays : (τ : Subᵛ (Δᵛ ▷Iᵛ) Γ) (r : Int ⌊ Δᵛ ⌋) → Unchangingᵛ (Gluedᴷ g C D [ τ ]ᴷᵛ) r → Unchangingᴳᵛ (g [ τ ]ᴳᵛ) r
  glued-same (glued-stays τ r k) σ f j l = transω (at-place j) (symω (at-place l))
    where
    at-place : ∀ j → Gluedᵛ (g [ τ ∘ᵛ (σ ,Iᵛ j) ]ᴳᵛ) ≡ω Gluedᵛ (g [ τ ∘ᵛ (σ ,Iᵛ start) ]ᴳᵛ)
    at-place j = congω (λ (X : Kan (_ ▷Fᵛ r ▷Iᵛ) _) → type-of X [ _,Fᵛ_ {r = r} σ f ,Iᵛ j ]ᵛᵀ) k
  top-stays (glued-stays τ r k) = stays-as (moved-types {A = Gluedᴷ g C D [ τ ]ᴷᵛ} {r} k (pFᵛ {r = always (faceᵛ (g [ τ ]ᴳᵛ))}))
    (transω (Gluedᴷ-moved g C D (τ ∘ᵛ on-face-line)) (Gluedᴷ-reached (g [ τ ∘ᵛ on-face-line ]ᴳᵛ) (C [ τ ∘ᵛ on-face-line ]ᶜʸ) (D [ τ ∘ᵛ on-face-line ]ᵈᵗ) (everywhere (faceᵛ (g [ τ ]ᴳᵛ)))))
    where
    on-face-line = pFᵛ {r = always (faceᵛ (g [ τ ]ᴳᵛ))} ↑Iᵛ
    stays-as : ∀ {Γ i} {A B : Kan (Γ ▷Iᵛ) i} {r : Int ⌊ Γ ⌋} → Unchangingᵛ A r → A ≡ω B → Unchangingᵛ B r
    stays-as k refl = k
  private
    on-cube-line : {τ : Subᵛ (yoᵛ Ψ ▷Iᵛ) Γ} (τ₀ : Subᵛ (yoᵛ (Ψ +)) Γ) → τ ≡ω τ₀ ∘ᵛ onᵛ {yoᵛ Ψ ▷Iᵛ} id → (r : Int (cube Ψ)) (k : Unchangingᵛ (Gluedᴷ g C D [ τ ]ᴷᵛ) r) (c : Unchangingᴳᵛ (g [ τ ]ᴳᵛ) r) (t : Tmᵛ (yoᵛ Ψ) (Gluedᵛ (g [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ))) →
      transpᵛ (Gluedᴷ g C D [ τ ]ᴷᵛ) r k t refl ≡ω carried C τ r c t
    on-cube-line {Ψ = Ψ} τ₀ refl r k c t = transp-by K O same Ψ id r reached k t
      where
      K = Gluedᴷ g C D [ τ₀ ]ᴷᵛ
      O = glued-operations (g [ τ₀ ]ᴳᵛ) (C [ τ₀ ]ᶜʸ)
      same = glued-moves-there τ₀
      reached : Reached O Ψ id r
      reached Φ δ f = same-moves-still {T = type-of K} (sym same) Φ (δ ↑I) (same-type-still K Φ (δ ↑I) (congω (_[ on-point {r = r} δ f ]ᴷᵛ) k))
  -- Transport in a glued type carries elements in the way that the glued type was given.
  transp-Gluedᵛ : (τ : Subᵛ (Δᵛ ▷Iᵛ) Γ) (r : Int ⌊ Δᵛ ⌋) (k : Unchangingᵛ (Gluedᴷ g C D [ τ ]ᴷᵛ) r) (c : Unchangingᴳᵛ (g [ τ ]ᴳᵛ) r) (t : Tmᵛ Δᵛ (Gluedᵛ (g [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ))) →
    transpᵛ (Gluedᴷ g C D [ τ ]ᴷᵛ) r k t refl ≡ω carried C τ r c t
  transp-Gluedᵛ τ r k c t = transp-everywhere (Gluedᴷ g C D [ τ ]ᴷᵛ) r k t (carried C τ r c t) (carried-term C τ r c t (syn-unchanging {A = Gluedᴷ g C D [ τ ]ᴷᵛ} {r} k)) λ Ψ σ →
    transω (on-cube-line (τ ∘ᵛ (σ ↑Iᵛ) ∘ᵛ to-line Ψ) (congω (λ ρ → τ ∘ᵛ (σ ↑Iᵛ) ∘ᵛ ρ) (line-same Ψ)) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = Gluedᴷ g C D [ τ ]ᴷᵛ} {r} k σ) (moved-unchanging {g = g [ τ ]ᴳᵛ} {r} c σ) (t [ σ ]ᵛ refl))
      (symω (carried-along C τ r c t σ (moved-unchanging {g = g [ τ ]ᴳᵛ} {r} c σ)))
  private
    on-cube : {τ : Subᵛ (yoᵛ Ψ) Γ} {Φ : Cube} (σ : Subᵛ (yoᵛ Φ) Γ) (ρ : Ψ ⇒ Φ) → τ ≡ω σ ∘ᵛ onᵛ ρ → {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (Gluedᵛ (g [ τ ]ᴳᵛ) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) (Gluedᵛ (g [ τ ]ᴳᵛ))) (b : Starts (Gluedᴷ g C D [ τ ]ᴷᵛ) {r} {s} c u a) →
      compᵛ (Gluedᴷ g C D [ τ ]ᴷᵛ) {r} {s} c u a b refl ≡ω joinedᴳ (g [ τ ]ᴳᵛ) {r} {s} c u a b
    on-cube σ ρ refl {r} {s} c u a b = comp-by (Gluedᴷ g C D [ σ ]ᴷᵛ) (glued-operations (g [ σ ]ᴳᵛ) (C [ σ ]ᶜʸ)) (glued-moves-there σ) ρ {r} {s} c u a b

  -- A composition in a glued type is glued from compositions.
  comp-Gluedᵛ : {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Gluedᵛ g [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Gluedᵛ g)) (b : Starts (Gluedᴷ g C D) {r} {s} c u a) →
    compᵛ (Gluedᴷ g C D) {r} {s} c u a b refl ≡ω joinedᴳ g {r} {s} c u a b
  comp-Gluedᵛ {r} {s} c u a b = equal-over-cubes _ _ (sym (joinedᴳ-term g {r} {s} c u a b (same-terms b))) λ Ψ σ →
    transω (on-cube {τ = σ} σ id refl {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b))
      (symω (joinedᴳ-moved g {r} {s} c u a b σ (moved-terms (_↑Fᵛ {r = r} σ) b)))
-- Transport in types glued along an equivalence
transp-givenᵛ : (r : Int ⌊ Γᵛ ⌋) (T : Kan (Γᵛ ▷Fᵛ r) i) (B : Kan Γᵛ i) (e : Tmᵛ (Γᵛ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ)))) (τ : Subᵛ (Δᵛ ▷Iᵛ) Γᵛ) (s : Int ⌊ Δᵛ ⌋)
  (k : Unchangingᵛ (Glueᴷ r T B e [ τ ]ᴷᵛ) s) (c : Unchangingᴳᵛ (given-byᵛ r T B e [ τ ]ᴳᵛ) s) (t : Tmᵛ Δᵛ (Gluedᵛ (given-byᵛ r T B e [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ))) →
  transpᵛ (Glueᴷ r T B e [ τ ]ᴷᵛ) s k t refl ≡ω given-carried (given-byᵛ r T B e [ τ ]ᴳᵛ) s c t (given-there r T B e (τ ∘ᵛ ⟨ finish ⟩Iᵛ))
transp-givenᵛ r T B e τ s k c t = transp-Gluedᵛ (given-byᵛ r T B e) (given-carrying r T B e) (given-determined r T B e) τ s k c t

-- Transport in compositions of types
transp-composedᵛ : (r : Int ⌊ Γᵛ ⌋) {q : Int (⌊ Γᵛ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γᵛ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γᵛ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) (τ : Subᵛ (Δᵛ ▷Iᵛ) Γᵛ) (s : Int ⌊ Δᵛ ⌋)
  (k : Unchangingᵛ (Compositionᴷ r {q} d A B b [ τ ]ᴷᵛ) s) (c : Unchangingᴳᵛ (composed-byᵛ r {q} d A B b [ τ ]ᴳᵛ) s) (t : Tmᵛ Δᵛ (Gluedᵛ (composed-byᵛ r {q} d A B b [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ))) →
  transpᵛ (Compositionᴷ r {q} d A B b [ τ ]ᴷᵛ) s k t refl ≡ω composed-carried (composed-byᵛ r {q} d A B b [ τ ]ᴳᵛ) s c t (composed-there r {q} d A B b (τ ∘ᵛ ⟨ finish ⟩Iᵛ))
transp-composedᵛ r {q} d A B b τ s k c t = transp-Gluedᵛ (composed-byᵛ r {q} d A B b) (composed-carrying r {q} d A B b) (composed-determined r {q} d A B b) τ s k c t
