open import Cubes.Decisions

module Valued.PathRules (decisions : Decisions) where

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
open import Syntax.Contexts
open import Syntax.PathOperations
open import Valued.Ends decisions
open import Valued.EndPoints decisions
open import Valued.PathMoves decisions hiding (to-line)
open import Valued.PathLaws decisions
open import Valued.PathType decisions
open import Valued.OverCubes decisions

reached-ends : (P : Endsᵛ (yoᵛ (Ψ +)) i) (r : Int (cube Ψ)) → Unchangingₑᵛ (P [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ₑᵛ) r → ∀ Φ (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → Same-endsᵛ P Φ (δ ↑I)
reached-ends P r c Φ δ f = congω (_[ on-point {r = r} δ f ]ₑᵛ) c

moved-ends : (P : Endsᵛ (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) → Unchangingₑᵛ P r → (σ : Subᵛ Δᵛ Γᵛ) → Unchangingₑᵛ (P [ σ ↑Iᵛ ]ₑᵛ) (r [ ⌊ σ ⌋ˢ ]I)
moved-ends P r c σ = congω (_[ (_↑Fᵛ {r = r} σ) ↑Iᵛ ]ₑᵛ) c

-- Transport and composition of paths are what the rules say.
over-cube-Path : {P : Endsᵛ (yoᵛ Ψ ▷Iᵛ) i} (P₀ : Endsᵛ (yoᵛ (Ψ +)) i) → P ≡ω P₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ₑᵛ → (r : Int (cube Ψ)) (k : Unchangingᵛ (Pathᴷ P) r) (c : Unchangingₑᵛ P r) (t : Tmᵛ (yoᵛ Ψ) (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Pathᴷ P) r k t refl ≡ω carryᴱ P r c t
over-cube-Path {Ψ = Ψ} P₀ refl r k c t = transp-by (Pathᴷ P₀) (path-operations P₀) (path-moves P₀) Ψ id r (reached-ends P₀ r c) k t
transp-Pathᵛ : (P : Endsᵛ (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Pathᴷ P) r) (c : Unchangingₑᵛ P r) (t : Tmᵛ Γᵛ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → transpᵛ (Pathᴷ P) r k t refl ≡ω carryᴱ P r c t
transp-Pathᵛ P r k c t = transp-everywhere (Pathᴷ P) r k t (carryᴱ P r c t) (carryᴱ-syn P r c t (syn-unchanging {A = Pathᴷ P} {r} k)) λ Ψ σ →
  transω (over-cube-Path (P [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ₑᵛ) (congω (λ τ → P [ (σ ↑Iᵛ) ∘ᵛ τ ]ₑᵛ) (line-same Ψ)) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = Pathᴷ P} {r} k σ) (moved-ends P r c σ) (t [ σ ]ᵛ refl))
    (symω (carryᴱ-moved P r c t σ (moved-ends P r c σ)))
compose-over-cube-Path : {G : Endsᵛ (yoᵛ Ψ) i} {Φ : Cube} (P : Endsᵛ (yoᵛ Φ) i) (ρ : Ψ ⇒ Φ) → G ≡ω P [ onᵛ ρ ]ₑᵛ → {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (Pathsᵛ G [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) (Pathsᵛ G)) (b : Starts (Pathᴷ G) {r} {s} c u a) →
  compᵛ (Pathᴷ G) {r} {s} c u a b refl ≡ω joinᴱ G {r} {s} c u a b
compose-over-cube-Path P ρ refl {r} {s} c u a b = comp-by (Pathᴷ P) (path-operations P) (path-moves P) ρ {r} {s} c u a b

comp-Pathᵛ : (P : Endsᵛ Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Pathsᵛ P [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (Pathsᵛ P)) (b : Starts (Pathᴷ P) {r} {s} c u a) →
  compᵛ (Pathᴷ P) {r} {s} c u a b refl ≡ω joinᴱ P {r} {s} c u a b
comp-Pathᵛ P {r} {s} c u a b = equal-over-cubes _ _ (sym (joinᴱ-syn P {r} {s} c u a b (same-terms b))) λ Ψ σ →
  transω (compose-over-cube-Path {G = P [ σ ]ₑᵛ} (P [ σ ]ₑᵛ) id refl {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b))
    (symω (transω (joinᴱ-moved P {r} {s} c u a b σ) (symω (joinᴱ-is (P [ σ ]ₑᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)))))
