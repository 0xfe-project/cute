import Cubes.Decisions

module Valued.GluedOperations (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Syntax.Glued
open import Cubes.Base Variables
open import Cubes.Forms
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Cubes Variables
open import Valued.CubeLines Variables
open import Valued.Operations Variables
open import Valued.Packing Variables
open import Valued.Points Variables decisions
open import Valued.Lines Variables decisions
open import Valued.Kept Variables decisions
open import Valued.SameMoves Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedSides Variables decisions
open import Valued.GluedJoined Variables decisions
open import Valued.GluedCompleted Variables decisions using (module Complete-glued; completed-moved)
open import Valued.GluedLine Variables decisions
open import Valued.GluedMoves Variables decisions
open Decisions decisions

-- How elements are carried along every line of gluings that comes from g
record Carryingᵛ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) : Setω₁ where
  field
    carried : ∀ {Δ} (τ : Subᵛ (Δ ▷Iᵛ) Γ) (r : Int ⌊ Δ ⌋) → Unchangingᴳᵛ (g [ τ ]ᴳᵛ) r → Tmᵛ Δ (Gluedᵛ (g [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ)) → Tmᵛ Δ (Gluedᵛ (g [ τ ∘ᵛ ⟨ finish ⟩Iᵛ ]ᴳᵛ))
    carried-term : ∀ {Δ} (τ : Subᵛ (Δ ▷Iᵛ) Γ) (r : Int ⌊ Δ ⌋) c t (c' : Unchanging (Glued ⌊ g [ τ ]ᴳᵛ ⌋ᴳ) r) → ⌊ carried τ r c t ⌋ᵗ ≡ transp (Glued ⌊ g [ τ ]ᴳᵛ ⌋ᴳ) r c' ⌊ t ⌋ᵗ refl
    carried-along : ∀ {Δ Θ} (τ : Subᵛ (Δ ▷Iᵛ) Γ) (r : Int ⌊ Δ ⌋) c t (σ : Subᵛ Θ Δ) c' → carried τ r c t [ σ ]ᵛ refl ≡ω carried (τ ∘ᵛ (σ ↑Iᵛ)) (r [ ⌊ σ ⌋ˢ ]I) c' (t [ σ ]ᵛ refl)
    carried-stays : ∀ {Δ} (τ : Subᵛ (Δ ▷Iᵛ) Γ) (r : Int ⌊ Δ ⌋) c t → r ≡ finish → (e : Gluedᵛ (g [ τ ∘ᵛ ⟨ finish ⟩Iᵛ ]ᴳᵛ) ≡ω Gluedᵛ (g [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ)) → carried τ r c t ≡ω t [ idᵛ ]ᵛ e
    carried-on-top : ∀ {Δ} (τ : Subᵛ (Δ ▷Iᵛ) Γ) (r : Int ⌊ Δ ⌋) c t (w : faceᵛ g [ ⌊ τ ⌋ˢ ]I ≡ finish) (k : Unchangingᵛ (top-ofᵛ (g [ τ ]ᴳᵛ) w) r) →
      at-topᵛ (g [ τ ∘ᵛ ⟨ finish ⟩Iᵛ ]ᴳᵛ) (cong (_[ ⟨ finish ⟩I ]I) w) (carried τ r c t) ≡ω transpᵛ (top-ofᵛ (g [ τ ]ᴳᵛ) w) r k (at-topᵛ (g [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ) (cong (_[ ⟨ start ⟩I ]I) w) t) refl
open Carryingᵛ public

_[_]ᶜʸ : {g : Gluingᵛ Γᵛ i} → Carryingᵛ g → (σ : Subᵛ Δᵛ Γᵛ) → Carryingᵛ (g [ σ ]ᴳᵛ)
carried (C [ σ ]ᶜʸ) τ = carried C (σ ∘ᵛ τ)
carried-term (C [ σ ]ᶜʸ) τ = carried-term C (σ ∘ᵛ τ)
carried-along (C [ σ ]ᶜʸ) τ = carried-along C (σ ∘ᵛ τ)
carried-stays (C [ σ ]ᶜʸ) τ = carried-stays C (σ ∘ᵛ τ)
carried-on-top (C [ σ ]ᶜʸ) τ = carried-on-top C (σ ∘ᵛ τ)

-- A glued type is built like the type on the face where the face is reached.
Builtᴳ : (h : Gluingᵛ (yoᵛ Φ) i) → Reached? (faceᵛ h) → Form (cube Φ) i
Builtᴳ {Φ = Φ} h (is-reached w) = form (movesᵛ (top-ofᵛ h w)) Φ id
Builtᴳ h (not-reached n) = glued

-- The glued type over a cube, with its operations
module _ {Ψ : Cube} {i : Nat} (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) where
  Stays-at : ∀ Φ → (Φ +) ⇒ Ψ → Prop
  Stays-at Φ ρ = Stayᴳ (g [ onᵛ {yoᵛ (Φ +)} ρ ]ᴳᵛ) (decide (Φ +) (faceᵛ g [ ρ ]I))

  line-unchanging : ∀ Φ ρ r → (∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Stays-at Φ' (ρ ∘ (δ ↑I))) → Unchangingᴳᵛ (g [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴳᵛ) r
  line-unchanging Φ ρ r h = stays-unchanging (g [ onᵛ {yoᵛ (Φ +)} ρ ]ᴳᵛ) r λ Φ' δ f → kept-stay (g [ onᵛ {yoᵛ (Φ' +)} (ρ ∘ (δ ↑I)) ]ᴳᵛ) (decide (Φ' +) (faceᵛ g [ ρ ∘ (δ ↑I) ]I)) (h Φ' δ f)

  glued-operations : Operations (Gluedᵛ g)
  built glued-operations Φ ρ = Builtᴳ (g [ onᵛ {yoᵛ Φ} ρ ]ᴳᵛ) (decide Φ (faceᵛ g [ ρ ]I))
  stays glued-operations = Stays-at
  stays-shift glued-operations Φ ρ s Φ' δ k = stay-shift (g [ onᵛ {yoᵛ (Φ +)} ρ ]ᴳᵛ) (decide (Φ +) (faceᵛ g [ ρ ]I)) s δ k (decide (Φ' +) (faceᵛ g [ ρ ∘ ((δ ∘ pI) ,I k) ]I))
  stays-const glued-operations Φ ρ = stay-same (g [ onᵛ {yoᵛ (Φ +)} (ρ ∘ pI) ]ᴳᵛ) refl (decide (Φ +) (faceᵛ g [ ρ ∘ pI ]I))
  stays-type glued-operations Φ ρ s = kind-same (kept-stay (g [ onᵛ {yoᵛ (Φ +)} ρ ]ᴳᵛ) (decide (Φ +) (faceᵛ g [ ρ ]I)) s)
  carriedᵒ glued-operations Φ ρ r h t = carried C (onᵛ {yoᵛ Φ ▷Iᵛ} ρ) r (line-unchanging Φ ρ r h) t
  carried-syn glued-operations Φ ρ r h t c = carried-term C (onᵛ {yoᵛ Φ ▷Iᵛ} ρ) r (line-unchanging Φ ρ r h) t c
  carried-shift glued-operations Φ ρ r h t Φ' δ = carried-along C (onᵛ {yoᵛ Φ ▷Iᵛ} ρ) r (line-unchanging Φ ρ r h) t (onᵛ δ) (line-unchanging Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) λ Φ'' δ' f → h Φ'' (δ ∘ δ') f)
  carried-reached glued-operations Φ ρ r h t f e = carried-stays C (onᵛ {yoᵛ Φ ▷Iᵛ} ρ) r (line-unchanging Φ ρ r h) t f e
  joinedᵒ glued-operations Φ ρ {r} {s} c u a b = joinedᴳ (g [ onᵛ ρ ]ᴳᵛ) {r} {s} c u a b
  joined-syn glued-operations Φ ρ {r} {s} c u a b b' = joinedᴳ-term (g [ onᵛ ρ ]ᴳᵛ) {r} {s} c u a b b'
  joined-shift glued-operations Φ ρ {r} {s} c u a b Φ' δ b' = joinedᴳ-moved (g [ onᵛ ρ ]ᴳᵛ) {r} {s} c u a b (onᵛ δ) b'
  joined-reached glued-operations Φ ρ {r} {s} c u a b f = joinedᴳ-reached (g [ onᵛ ρ ]ᴳᵛ) {r} {s} c u a b f
  completedᵒ glued-operations v Φ ρ K u = Complete-glued.completed v (g [ onᵛ ρ ]ᴳᵛ) K u
  completed-syn glued-operations v Φ ρ K u = Complete-glued.syn-completed v (g [ onᵛ ρ ]ᴳᵛ) K u
  completed-shift glued-operations v Φ ρ K u Φ' δ = completed-moved v (g [ onᵛ ρ ]ᴳᵛ) K u (onᵛ δ)
  completed-reached glued-operations v Φ ρ K u f = Complete-glued.completed-reached v (g [ onᵛ ρ ]ᴳᵛ) K u f
