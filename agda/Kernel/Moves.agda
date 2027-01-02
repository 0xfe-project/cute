module Kernel.Moves where

open import Equality
open import Syntax.Contexts
open import Terms.TwoUniverses using (Π; lam; app; Πη; Σ; pair; part₁; part₂; pair-parts)
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Kan using (unchanging-at)
open import Syntax.Universes
open import Kernel.Heff hiding (Int; each)
open import Kernel.Worlds
open import Kernel.Mentioned
open import Kernel.Meanings
import Kernel.Interval as K
open import Kernel.Value

-- A value keeps its meaning in a later world, where there are more variables or more is known about the old ones.
past : {ρ : World Γ} {s : K.Substitution} {ρ' : World Δ} {ρ'' : World Θ} {σ : Sub Δ Γ} {δ : Sub Θ Δ} →
  Through ρ s ρ' σ → Through ρ' [] ρ'' δ → Through ρ s ρ'' (σ ∘ δ)
past h k .puts n p = point-weaken (nothing-put (k .puts)) (h .puts n p)
past {δ = δ} h k .places ν at a = h .places (δ ∘ ν) at (k .places ν at a)
past h k .elements n e = k .elements n (h .elements n e)

moved-on : {x : Entry Δ} {σ : Sub Δ Γ} (δ : Sub Θ Δ) (y : Entry Γ) → x ≡ moved σ y → moved δ x ≡ moved (σ ∘ δ) y
moved-on {σ = σ} δ y e = trans (cong (moved δ) e) (moved-twice σ δ y)

seen-twice : (σ : Sub Δ Γ) (δ : Sub Θ Δ) (S : Entries Γ) → seen δ (seen σ S) ≡ seen (σ ∘ δ) S
seen-twice σ δ [] = refl
seen-twice σ δ (x ∷ S) = trans (cong (_∷ seen δ (seen σ S)) (moved-twice σ δ x)) (cong (moved (σ ∘ δ) x ∷_) (seen-twice σ δ S))

moved-body-twice : (σ : Sub Δ Γ) (δ : Sub Θ Δ) (w : Body Γ) → moved-body δ (moved-body σ w) ≡ moved-body (σ ∘ δ) w
moved-body-twice σ δ (body A x) = cong (body (A [ σ ∘ δ ]T)) (moved-twice (σ ↑) (δ ↑) x)

body-on : {w : Body Δ} {σ : Sub Δ Γ} (δ : Sub Θ Δ) (w' : Body Γ) → w ≡ moved-body σ w' → moved-body δ w ≡ moved-body (σ ∘ δ) w'
body-on {σ = σ} δ w' e = trans (cong (moved-body δ) e) (moved-body-twice σ δ w')

module _ (means : Definitions) where
  -- There is something under a binder only where variables are allowed.
  module _ (at : Nat → Nat) where
    private
      moved-values : (σ : Sub Γ Δ) (δ : Sub Θ Γ) {ρ' : World Θ} {vs : List Value} (S : Entries Δ) →
        Values-are means at ρ' vs (seen δ (seen σ S)) → Values-are means at ρ' vs (seen (σ ∘ δ) S)
      moved-values σ δ S = taken (Values-are means at _ _) (seen-twice σ δ S)

    value-moves : {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} {v : Value} {x : Entry Γ} → Through ρ [] ρ' σ →
      Value-is means at ρ v x → Value-is means at ρ' v (moved σ x)
    later-moves : {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} {r : Run Value} {x : Entry Γ} → Through ρ [] ρ' σ →
      Later-is means at ρ r x → Later-is means at ρ' r (moved σ x)
    neutral-moves : {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} {n : Neutral} {x : Entry Γ} → Through ρ [] ρ' σ →
      Neutral-is means at ρ n x → Neutral-is means at ρ' n (moved σ x)
    unfolding-moves : {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} {u : Unfolding} {x : Entry Γ} → Through ρ [] ρ' σ →
      Unfolding-is means at ρ u x → Unfolding-is means at ρ' u (moved σ x)
    closure-moves : {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} {b : Clo} {w : Body Γ} → Through ρ [] ρ' σ →
      Closure-is means at ρ b w → Closure-is means at ρ' b (moved-body σ w)
    line-moves : {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} {b : Line} {x : Entry (Γ ▷I)} → Through ρ [] ρ' σ →
      Line-is means at ρ b x → Line-is means at ρ' b (moved (σ ↑I) x)
    values-move : {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} {vs : List Value} {S : Entries Γ} → Through ρ [] ρ' σ →
      Values-are means at ρ vs S → Values-are means at ρ' vs (seen σ S)

    value-moves h (univ-is e) = univ-is (cong (moved _) e)
    value-moves h (pi-is a b e) = pi-is (value-moves h a) (closure-moves h b) (cong (moved _) e)
    value-moves h (lam-is b e) = lam-is (closure-moves h b) (cong (moved _) e)
    value-moves h (sigma-is a b e) = sigma-is (value-moves h a) (closure-moves h b) (cong (moved _) e)
    value-moves h (tuple-is a b e) = tuple-is (value-moves h a) (value-moves h b) (cong (moved _) e)
    value-moves h (path-is w a u v e) = path-is w (line-moves h a) (value-moves h u) (value-moves h v) (cong (moved _) e)
    value-moves h (along-is b e) = along-is (line-moves h b) (cong (moved _) e)
    value-moves h (dim-is p e) = dim-is (through-point p h) (cong (moved _) e)
    value-moves h (neutral-is n u c) = neutral-is (neutral-moves h n) (unfolding-moves h u) c
    value-moves h (lazy-is r) = lazy-is (later-moves h r)

    later-moves h (done-is v) = done-is (value-moves h v)
    later-moves h refused-is = refused-is
    later-moves h stuck-is = stuck-is

    neutral-moves h (var-is e e') = var-is (h .elements _ e) (cong (moved _) e')
    neutral-moves {σ = σ} h (const-is known e) = const-is known (moved-on σ _ e)
    neutral-moves h (app-is n u e) = app-is (neutral-moves h n) (value-moves h u) (cong (moved _) e)
    neutral-moves h (fst-is n e) = fst-is (neutral-moves h n) (cong (moved _) e)
    neutral-moves h (snd-is n e) = snd-is (neutral-moves h n) (cong (moved _) e)
    neutral-moves h (point-is n u v p e) = point-is (neutral-moves h n) (value-moves h u) (value-moves h v) (through-point p h) (cong (moved _) e)

    neutral-moves {σ = σ} h (transp-is {A = A} {k} {c} w a p u e) = transp-is {c = unchanging-at {A = A} {k} c σ} w (line-moves h a) (through-point p h) (value-moves h u) (cong (moved _) e)

    unfolding-moves h rigid-is = rigid-is
    unfolding-moves h (unfolds-is r) = unfolds-is (later-moves h r)

    closure-moves {σ = δ} h (closure-is {S = S} {σ} {A = A} {x} vs l t e) =
      closure-is (moved-values σ δ S (values-move h vs)) l t (body-on δ (body A x) e)
    closure-moves {σ = δ} h (afterward-is {w' = w'} b k e) = afterward-is b (past k h) (body-on δ w' e)
    closure-moves {σ = δ} h (applied-is v e) = applied-is (value-moves h v) (cong (moved-body δ) e)
    closure-moves {σ = δ} h (applied-too-is v e) = applied-too-is (value-moves h v) (cong (moved-body δ) e)

    closure-moves {σ = δ} h (carried-is {σ = σ} {A} {B} {s} {m} {c} {t} w a b p v k e) = carried-is {σ = σ ∘ δ} {A} {B} {s} {m} {c} {t} w a b p v (past k h) (body-on {σ = σ} δ (carried-body A B s m c t) e)

    line-moves {σ = δ} h (line-is {S = S} {σ} {y} vs l t e) = line-is (moved-values σ δ S (values-move h vs)) l t (moved-on (δ ↑I) y e)
    line-moves {σ = δ} h (afterward-is {y = y} b k e) = afterward-is b (past k h) (moved-on (δ ↑I) y e)
    line-moves {σ = δ} h (abstracted-is {y = y} v k e) = abstracted-is v (past k h) (moved-on (δ ↑I) y e)

    values-move h [] = []
    values-move h (v ∷ vs) = value-moves h v ∷ values-move h vs
