import Cubes.Decisions

module Valued.GluedKeeps (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Syntax.Glued
open import Cubes.Base Variables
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
open import Valued.GluedCompleted Variables decisions using (completed-there)
open import Valued.GluedLine Variables decisions
open import Valued.GluedMoves Variables decisions
open import Valued.GluedOperations Variables decisions
open import Valued.GluedOnTop Variables decisions hiding (joined-there)
import Valued.GluedOnTop
open import Valued.Restrict Variables decisions public
open Decisions decisions

-- Where the face is reached, the operations are those of the type given there.
module _ {Ψ : Cube} {i : Nat} (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) (f : faceᵛ g ≡ finish) where
  private
    K : Kan (yoᵛ Ψ) i
    K = top-ofᵛ g f

    same-stays : ∀ Φ ρ (d : Reached? (faceᵛ g [ ρ ]I)) → Stayᴳ (g [ onᵛ {yoᵛ (Φ +)} ρ ]ᴳᵛ) d ≡ still (movesᵛ K) Φ ρ
    same-stays Φ ρ (is-reached w) = cong (λ M → still M Φ id) (sym (moves-∥ K ρ))
    same-stays Φ ρ (not-reached n) = nothing (n (cong (_[ ρ ]I) f))

    same-form : ∀ Φ ρ (d : Reached? (faceᵛ g [ ρ ]I)) → Builtᴳ (g [ onᵛ {yoᵛ Φ} ρ ]ᴳᵛ) d ≡ form (movesᵛ K) Φ ρ
    same-form Φ ρ (is-reached w) = cong (λ M → form M Φ id) (sym (moves-∥ K ρ))
    same-form Φ ρ (not-reached n) = nothing (n (cong (_[ ρ ]I) f))

    E : Gluedᵛ g ≡ω type-of K
    E = Glued-reachedᵛ g f
    carried-there : ∀ Φ ρ r h (k : Unchangingᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r) t → carriedᵒ (glued-operations g C) Φ ρ r h t ≡ω
      transpᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r k (t [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ} (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) (symω E)) (congω (_[ onᵛ {yoᵛ Φ} (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ) E)
    carried-there Φ ρ r h k t = from-top (g [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᴳᵛ) (cong (_[ ρ ∘ ⟨ finish ⟩I ]I) f) (carried-on-top C (onᵛ {yoᵛ Φ ▷Iᵛ} ρ) r (line-unchanging g C Φ ρ r h) t (cong (_[ ρ ]I) f) k)
    joined-there : ∀ Φ ρ {r s} c u a b b' → joinedᵒ (glued-operations g C) Φ ρ {r} {s} c u a b ≡ω
      compᵛ (K [ onᵛ ρ ]ᴷᵛ) {r} {s} c (u [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ ▷Iᵛ ▷Fᵛ s} (ρ ∘ pI ∘ pF) ]ᵛᵀ) (symω E)) (a [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ) (symω E)) b' (congω (_[ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ) E)
    joined-there Φ ρ {r} {s} c u a b b' = Valued.GluedOnTop.joined-there Variables decisions (g [ onᵛ ρ ]ᴳᵛ) (cong (_[ ρ ]I) f) {r} {s} c u a b b'
  reached-moving : moving-by (glued-operations g C) ≡ movingᵛ K
  reached-moving = like-type K E (glued-operations g C) (λ Φ ρ → same-form Φ ρ (decide Φ (faceᵛ g [ ρ ]I))) (λ Φ ρ → same-stays Φ ρ (decide (Φ +) (faceᵛ g [ ρ ]I))) carried-there joined-there
    λ v Φ ρ K u → completed-there v (g [ onᵛ ρ ]ᴳᵛ) (cong (_[ ρ ]I) f) K u
-- The glued type over a cube, with its operations, known by its laws
opaque
  movingᴳ : (g : Gluingᵛ (yoᵛ Ψ) i) → Carryingᵛ g → Moving Ψ i
  movingᴳ g C = moving-by (glued-operations g C)

  movingᴳ-is : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) → movingᴳ g C ≡ moving-by (glued-operations g C)
  movingᴳ-is g C = refl

  movingᴳ-∥ : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) (ρ : Φ ⇒ Ψ) → restrict (movingᴳ g C) ρ ≡ movingᴳ (g [ onᵛ ρ ]ᴳᵛ) (C [ onᵛ ρ ]ᶜʸ)
  movingᴳ-∥ g C ρ = refl

movingᴳ-reached : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) (f : faceᵛ g ≡ finish) → movingᴳ g C ≡ movingᵛ (top-ofᵛ g f)
movingᴳ-reached g C f = trans (movingᴳ-is g C) (reached-moving g C f)
-- A line of gluings that is equal to its start is carried in the same way.
Line-determined : (h : Gluingᵛ (yoᵛ (Φ +)) i) → Carryingᵛ h → Prop
Line-determined h C = h ≡ω h [ onᵛ at-start ]ᴳᵛ → movingᴳ h C ≡ movingᴳ (h [ onᵛ at-start ]ᴳᵛ) (C [ onᵛ at-start ]ᶜʸ)
-- Two gluings whose types on the face are equal have the same operations where the face is reached.
tops-move : (h h' : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ h) (C' : Carryingᵛ h') (w : faceᵛ h ≡ finish) (w' : faceᵛ h' ≡ finish) → top-ofᵛ h w ≡ω top-ofᵛ h' w' → movingᴳ h C ≡ movingᴳ h' C'
tops-move h h' C C' w w' e = trans (movingᴳ-reached h C w) (trans (same-types-move e) (sym (movingᴳ-reached h' C' w')))
-- A line of glued types that stays the same has the same operations as its start.
line-keeps : (h : Gluingᵛ (yoᵛ (Φ +)) i) (C : Carryingᵛ h) → Line-determined h C → (d : Reached? (faceᵛ h)) → Stayᴳ h d → movingᴳ h C ≡ movingᴳ (h [ onᵛ at-start ]ᴳᵛ) (C [ onᵛ at-start ]ᶜʸ)
line-keeps h C D (not-reached n) s = D s
line-keeps {Φ = Φ} h C D (is-reached w) s = tops-move h (h [ onᵛ {yoᵛ (Φ +)} {Φ +} (at-start {Φ}) ]ᴳᵛ) C (C [ onᵛ {yoᵛ (Φ +)} {Φ +} (at-start {Φ}) ]ᶜʸ) w (cong (_[ at-start {Φ} ]I) w) (tops-same (kept-stay h (is-reached w) s) w (cong (_[ at-start {Φ} ]I) w))
-- This holds for every line of a gluing over a cube.
record Determined {Ψ : Cube} {i : Nat} {g : Gluingᵛ (yoᵛ Ψ) i} (C : Carryingᵛ g) : Propω where
  field
    determined : ∀ Φ (ρ : (Φ +) ⇒ Ψ) → Line-determined (g [ onᵛ {yoᵛ (Φ +)} ρ ]ᴳᵛ) (C [ onᵛ {yoᵛ (Φ +)} ρ ]ᶜʸ)
open Determined public

keeps-of-moving : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) → Determined C → ∀ Φ ρ → Stays-at g C Φ ρ → restrict (movingᴳ g C) ρ ≡ restrict (restrict (movingᴳ g C) ρ) at-start
keeps-of-moving {Ψ = Ψ} g C D Φ ρ s = trans (movingᴳ-∥ g C ρ) (trans (line-keeps (g [ onᵛ {yoᵛ (Φ +)} ρ ]ᴳᵛ) (C [ onᵛ {yoᵛ (Φ +)} ρ ]ᶜʸ) (determined D Φ ρ) (decide (Φ +) (faceᵛ g [ ρ ]I)) s)
  (trans (sym (movingᴳ-∥ (g [ onᵛ {yoᵛ (Φ +)} ρ ]ᴳᵛ) (C [ onᵛ {yoᵛ (Φ +)} ρ ]ᶜʸ) at-start)) (sym (cong (λ M → restrict M at-start) (movingᴳ-∥ g C ρ)))))
-- Where a line stays the same, the operations stay the same too.
opaque
  unfolding movingᴳ

  glued-keeps : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) → Determined C → Keeps (moves-from (glued-operations g C))
  glued-keeps g C D Φ ρ s = keeps-of-moving g C D Φ ρ s

-- The operations of a glued type over a cube, known by their laws
opaque
  glued-moves : (g : Gluingᵛ (yoᵛ Ψ) i) → Carryingᵛ g → Moves (saysᵛ (Gluedᵛ g))
  glued-moves g C = moves-from (glued-operations g C)

  glued-moves-is : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) → glued-moves g C ≡ moves-from (glued-operations g C)
  glued-moves-is g C = refl

  glued-moves-∥ : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) (ρ : Φ ⇒ Ψ) → glued-moves g C ∥ᴷ ρ ≡ glued-moves (g [ onᵛ ρ ]ᴳᵛ) (C [ onᵛ ρ ]ᶜʸ)
  glued-moves-∥ g C ρ = refl

  glued-moves-keep : (g : Gluingᵛ (yoᵛ Ψ) i) (C : Carryingᵛ g) → Determined C → Keeps (glued-moves g C)
  glued-moves-keep g C D = glued-keeps g C D
