open import Cubes.Decisions

module Valued.SumRules (decisions : Decisions) where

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
open import Valued.Terms
open import Valued.Kept decisions
open import Valued.Computed decisions
open import Valued.OverCubes decisions
open import Syntax.Sums
open import Syntax.SumOperations
open import Valued.Sums
open import Valued.SumViews
open import Valued.SumType decisions
open import Valued.RaisedRules decisions using (reached-type)

-- Elements of a sum are carried and composed in the type they come from.
carried-left : (A B : Kan (yoᵛ Ψ ▷Iᵛ) i) (r : Int (cube Ψ)) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) (a : Tmᵛ (yoᵛ Ψ) (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  carryˢ A B r c c' (viewᵛ (inlᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ} a refl)) ≡ω inlᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ A r c a refl) refl
carried-left A B r c c' a = congω (carryˢ A B r c c') (one-view (viewᵛ _) (from-left a refl))

transp-over-left : {A B : Kan (yoᵛ Ψ ▷Iᵛ) i} (A₀ B₀ : Kan (yoᵛ (Ψ +)) i) → A ≡ω A₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ → B ≡ω B₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ → (r : Int (cube Ψ)) (k : Unchangingᵛ (Sumᴷ A B) r) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) (a : Tmᵛ (yoᵛ Ψ) (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Sumᴷ A B) r k (inlᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ} a refl) refl ≡ω inlᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ A r c a refl) refl
transp-over-left {Ψ = Ψ} A₀ B₀ refl refl r k c c' a = transω (transp-by (Sumᴷ A₀ B₀) (sum-operations A₀ B₀) (sum-moves A₀ B₀) Ψ id r (λ Φ δ f → both (reached-type A₀ r c Φ δ f) (reached-type B₀ r c' Φ δ f)) k (inlᵛ a refl))
  (carried-left (A₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ) (B₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ) r _ _ a)

transp-inlᵛ : (A B : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Sumᴷ A B) r) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) (a : Tmᵛ Γᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Sumᴷ A B) r k (inlᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ} a refl) refl ≡ω inlᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ A r c a refl) refl
transp-inlᵛ A B r k c c' a = transp-everywhere (Sumᴷ A B) r k _ _ (sym (transp-inl ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ r (syn-unchanging {A = Sumᴷ A B} {r} k) (syn-unchanging {A = A} {r} c) ⌊ a ⌋ᵗ)) λ Ψ σ →
  transp-over-left (A [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ᴷᵛ) (B [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ᴷᵛ) (congω (λ τ → A [ (σ ↑Iᵛ) ∘ᵛ τ ]ᴷᵛ) (line-same Ψ)) (congω (λ τ → B [ (σ ↑Iᵛ) ∘ᵛ τ ]ᴷᵛ) (line-same Ψ))
    (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = Sumᴷ A B} {r} k σ) (moved-types {A = A} {r} c σ) (moved-types {A = B} {r} c' σ) (a [ σ ]ᵛ refl)

inl-sameᵛ : {A B : Tyᵛ Γᵛ i} {a a' : Tmᵛ Γᵛ A} → inlᵛ {A = A} {B} a refl ≡ω inlᵛ {A = A} {B} a' refl → a ≡ω a'
inl-sameᵛ {A = A} {B} {a} e = congω (λ v → leftᵛ A B a v refl) e

compose-over-left : {G H : Kan (yoᵛ Ψ) i} {Φ : Cube} (A B : Kan (yoᵛ Φ) i) (ρ : Ψ ⇒ Φ) → G ≡ω A [ onᵛ ρ ]ᴷᵛ → H ≡ω B [ onᵛ ρ ]ᴷᵛ → {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (type-of G [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) (type-of G))
  (b : Starts (Sumᴷ G H) {r} {s} c (inlᵛ {A = type-of G [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of H [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inlᵛ {A = type-of G} {type-of H} a refl)) (b' : Starts G {r} {s} c u a) →
  compᵛ (Sumᴷ G H) {r} {s} c (inlᵛ {A = type-of G [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of H [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inlᵛ {A = type-of G} {type-of H} a refl) b refl ≡ω inlᵛ {A = type-of G} {type-of H} (compᵛ G {r} {s} c u a b' refl) refl
compose-over-left A B ρ refl refl {r} {s} c u a b b' = transω (comp-by (Sumᴷ A B) (sum-operations A B) (sum-moves A B) ρ {r} {s} c (inlᵛ {A = type-of (A [ onᵛ ρ ]ᴷᵛ) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of (B [ onᵛ ρ ]ᴷᵛ) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inlᵛ {A = type-of (A [ onᵛ ρ ]ᴷᵛ)} {type-of (B [ onᵛ ρ ]ᴷᵛ)} a refl) b)
  (congω (joinˢ (A [ onᵛ ρ ]ᴷᵛ) (B [ onᵛ ρ ]ᴷᵛ) {r} {s} c (inlᵛ u refl) b) (one-view (viewᵛ _) (from-left a refl)))

comp-inlᵛ : (A B : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of A))
  (b : Starts (Sumᴷ A B) {r} {s} c (inlᵛ {A = type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inlᵛ {A = type-of A} {type-of B} a refl)) →
  compᵛ (Sumᴷ A B) {r} {s} c (inlᵛ {A = type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inlᵛ {A = type-of A} {type-of B} a refl) b refl ≡ω inlᵛ {A = type-of A} {type-of B} (compᵛ A {r} {s} c u a (inl-sameᵛ {A = type-of A [ pFᵛ {r = r} ]ᵛᵀ} {type-of B [ pFᵛ {r = r} ]ᵛᵀ} b) refl) refl
comp-inlᵛ A B {r} {s} c u a b = equal-over-cubes _ _ (comp-inl ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)) λ Ψ σ →
  compose-over-left {G = A [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} (A [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) id refl refl {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b) _

carried-right : (A B : Kan (yoᵛ Ψ ▷Iᵛ) i) (r : Int (cube Ψ)) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) (a : Tmᵛ (yoᵛ Ψ) (type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  carryˢ A B r c c' (viewᵛ (inrᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ} a refl)) ≡ω inrᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ B r c' a refl) refl
carried-right A B r c c' a = congω (carryˢ A B r c c') (one-view (viewᵛ _) (from-right a refl))

transp-over-right : {A B : Kan (yoᵛ Ψ ▷Iᵛ) i} (A₀ B₀ : Kan (yoᵛ (Ψ +)) i) → A ≡ω A₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ → B ≡ω B₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ → (r : Int (cube Ψ)) (k : Unchangingᵛ (Sumᴷ A B) r) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) (a : Tmᵛ (yoᵛ Ψ) (type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Sumᴷ A B) r k (inrᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ} a refl) refl ≡ω inrᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ B r c' a refl) refl
transp-over-right {Ψ = Ψ} A₀ B₀ refl refl r k c c' a = transω (transp-by (Sumᴷ A₀ B₀) (sum-operations A₀ B₀) (sum-moves A₀ B₀) Ψ id r (λ Φ δ f → both (reached-type A₀ r c Φ δ f) (reached-type B₀ r c' Φ δ f)) k (inrᵛ a refl))
  (carried-right (A₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ) (B₀ [ onᵛ {yoᵛ Ψ ▷Iᵛ} id ]ᴷᵛ) r _ _ a)

transp-inrᵛ : (A B : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Sumᴷ A B) r) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) (a : Tmᵛ Γᵛ (type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  transpᵛ (Sumᴷ A B) r k (inrᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ} a refl) refl ≡ω inrᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ B r c' a refl) refl
transp-inrᵛ A B r k c c' a = transp-everywhere (Sumᴷ A B) r k _ _ (sym (transp-inr ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ r (syn-unchanging {A = Sumᴷ A B} {r} k) (syn-unchanging {A = B} {r} c') ⌊ a ⌋ᵗ)) λ Ψ σ →
  transp-over-right (A [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ᴷᵛ) (B [ (σ ↑Iᵛ) ∘ᵛ to-line Ψ ]ᴷᵛ) (congω (λ τ → A [ (σ ↑Iᵛ) ∘ᵛ τ ]ᴷᵛ) (line-same Ψ)) (congω (λ τ → B [ (σ ↑Iᵛ) ∘ᵛ τ ]ᴷᵛ) (line-same Ψ))
    (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = Sumᴷ A B} {r} k σ) (moved-types {A = A} {r} c σ) (moved-types {A = B} {r} c' σ) (a [ σ ]ᵛ refl)

inr-sameᵛ : {A B : Tyᵛ Γᵛ i} {a a' : Tmᵛ Γᵛ B} → inrᵛ {A = A} {B} a refl ≡ω inrᵛ {A = A} {B} a' refl → a ≡ω a'
inr-sameᵛ {A = A} {B} {a} e = congω (λ v → rightᵛ A B a v refl) e

compose-over-right : {G H : Kan (yoᵛ Ψ) i} {Φ : Cube} (A B : Kan (yoᵛ Φ) i) (ρ : Ψ ⇒ Φ) → G ≡ω A [ onᵛ ρ ]ᴷᵛ → H ≡ω B [ onᵛ ρ ]ᴷᵛ → {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (type-of H [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) (type-of H))
  (b : Starts (Sumᴷ G H) {r} {s} c (inrᵛ {A = type-of G [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of H [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inrᵛ {A = type-of G} {type-of H} a refl)) (b' : Starts H {r} {s} c u a) →
  compᵛ (Sumᴷ G H) {r} {s} c (inrᵛ {A = type-of G [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of H [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inrᵛ {A = type-of G} {type-of H} a refl) b refl ≡ω inrᵛ {A = type-of G} {type-of H} (compᵛ H {r} {s} c u a b' refl) refl
compose-over-right A B ρ refl refl {r} {s} c u a b b' = transω (comp-by (Sumᴷ A B) (sum-operations A B) (sum-moves A B) ρ {r} {s} c (inrᵛ {A = type-of (A [ onᵛ ρ ]ᴷᵛ) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of (B [ onᵛ ρ ]ᴷᵛ) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inrᵛ {A = type-of (A [ onᵛ ρ ]ᴷᵛ)} {type-of (B [ onᵛ ρ ]ᴷᵛ)} a refl) b)
  (congω (joinˢ (A [ onᵛ ρ ]ᴷᵛ) (B [ onᵛ ρ ]ᴷᵛ) {r} {s} c (inrᵛ u refl) b) (one-view (viewᵛ _) (from-right a refl)))

comp-inrᵛ : (A B : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of B))
  (b : Starts (Sumᴷ A B) {r} {s} c (inrᵛ {A = type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inrᵛ {A = type-of A} {type-of B} a refl)) →
  compᵛ (Sumᴷ A B) {r} {s} c (inrᵛ {A = type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inrᵛ {A = type-of A} {type-of B} a refl) b refl ≡ω inrᵛ {A = type-of A} {type-of B} (compᵛ B {r} {s} c u a (inr-sameᵛ {A = type-of A [ pFᵛ {r = r} ]ᵛᵀ} {type-of B [ pFᵛ {r = r} ]ᵛᵀ} b) refl) refl
comp-inrᵛ A B {r} {s} c u a b = equal-over-cubes _ _ (comp-inr ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)) λ Ψ σ →
  compose-over-right {G = A [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} (A [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) id refl refl {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b) _
