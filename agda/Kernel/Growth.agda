module Kernel.Growth where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Universes
open import Kernel.Heff hiding (Int; each)
open import Kernel.LevelCorrect using (level)
open import Kernel.Worlds
open import Kernel.Meanings
open import Kernel.Covered using (Uses; With-paths; With-transport; with-paths; with-transport)
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Value

-- A term stands for the same when other numbers are chosen for level variables that it does not use.
module _ (count : Nat) {at at' : Nat → Nat} (agree : ∀ v → (v < count) ≡ True → at v ≡ at' v) where
  private
    first-true : ∀ {a b} → (a && b) ≡ True → a ≡ True
    first-true {True} e = refl

    second-true : ∀ {a b} → (a && b) ≡ True → b ≡ True
    second-true {True} e = e

  level-same : ∀ l → Below count l → level at l ≡ level at' l
  level-same (K.MkLevel least vs) e = cong (max least) (each vs e)
    where
    each : ∀ vs → list-all (λ v → v < count) (list-map fst vs) ≡ True → Kernel.LevelCorrect.largest at vs ≡ Kernel.LevelCorrect.largest at' vs
    each [] e = refl
    each ((v , k) ∷ vs) e = trans (cong (λ n → max (k + n) (Kernel.LevelCorrect.largest at vs)) (agree v (first-true e)))
      (cong (max (k + at' v)) (each vs (second-true {v < count} e)))

  chosen-agree : ∀ {ks} → All-below count ks → ∀ v → (v < list-length ks) ≡ True → chosen at ks v ≡ chosen at' ks v
  chosen-agree bs v = by bs v
    where
    by : ∀ {d ks} → All-below count ks → ∀ v → (v < list-length ks) ≡ True → level at (fromMaybe d (list-index v ks)) ≡ level at' (fromMaybe d (list-index v ks))
    by (_∷_ {l} b bs) zero e = level-same l b
    by (b ∷ bs) (suc v) e = by bs v e

  module _ (means : Definitions) where
    levels-change : ∀ {S : Entries Γ} {t x} → Term-is means count at S t x → Term-is means count at' S t x
    levels-change (const-is known b e) = const-is known b (trans e (cong (moved ε) (known .fixed (chosen-agree b))))
    levels-change (univ-is {l} b e) = univ-is b (trans e (cong (λ i → type (U i)) (level-same l b)))
    levels-change (var-is h) = var-is h
    levels-change (pi-is a b e) = pi-is (levels-change a) (levels-change b) e
    levels-change (lam-is a e) = lam-is (levels-change a) e
    levels-change (app-is a b e) = app-is (levels-change a) (levels-change b) e
    levels-change (sigma-is a b e) = sigma-is (levels-change a) (levels-change b) e
    levels-change (tuple-is a b e) = tuple-is (levels-change a) (levels-change b) e
    levels-change (fst-is a e) = fst-is (levels-change a) e
    levels-change (snd-is a e) = snd-is (levels-change a) e
    levels-change (path-is w a b c e) = path-is w (levels-change a) (levels-change b) (levels-change c) e
    levels-change (along-is a e) = along-is (levels-change a) e
    levels-change (point-is a b c d e) = point-is (levels-change a) (levels-change b) (levels-change c) (levels-change d) e
    levels-change (transp-is {c = c} w a b d e) = transp-is {c = c} w (levels-change a) (levels-change b) (levels-change d) e
    levels-change (start-is e) = start-is e
    levels-change (finish-is e) = finish-is e
    levels-change (meet-is a b e) = meet-is (levels-change a) (levels-change b) e
    levels-change (join-is a b e) = join-is (levels-change a) (levels-change b) e
    levels-change (opposite-is a e) = opposite-is (levels-change a) e
    levels-change (let-is a b c) = let-is (levels-change a) (levels-change b) (levels-change c)

-- When new names get a meaning, everything keeps the one it had.
module _ {means means' : Definitions} (same-uses : means .uses ≡ means' .uses) (grows : ∀ {n k} → Known means n k → ∀ at → means .entry n at ≡ means' .entry n at) where
  still-known : ∀ {n k} → Known means n k → Known means' n k
  still-known known .an-element at = by (grows known at) (known .an-element at)
    where
    by : ∀ {x y : Entry ◇} → x ≡ y → Is-element x → Is-element y
    by refl h = h
  still-known known .fixed {at} {at'} h = trans (sym (grows known at)) (trans (known .fixed h) (grows known at'))

  paths-still : With-paths (means .uses) → With-paths (means' .uses)
  paths-still w = carry₀ (λ u _ → With-paths u) w same-uses

  transport-still : With-transport (means .uses) → With-transport (means' .uses)
  transport-still w = carry₀ (λ u _ → With-transport u) w same-uses

  term-grows : ∀ {count at} {S : Entries Γ} {t x} → Term-is means count at S t x → Term-is means' count at S t x
  term-grows (const-is known b e) = const-is (still-known known) b (trans e (cong (moved ε) (grows known _)))
  term-grows (univ-is b e) = univ-is b e
  term-grows (var-is h) = var-is h
  term-grows (pi-is a b e) = pi-is (term-grows a) (term-grows b) e
  term-grows (lam-is a e) = lam-is (term-grows a) e
  term-grows (app-is a b e) = app-is (term-grows a) (term-grows b) e
  term-grows (sigma-is a b e) = sigma-is (term-grows a) (term-grows b) e
  term-grows (tuple-is a b e) = tuple-is (term-grows a) (term-grows b) e
  term-grows (fst-is a e) = fst-is (term-grows a) e
  term-grows (snd-is a e) = snd-is (term-grows a) e
  term-grows (path-is w a b c e) = path-is (paths-still w) (term-grows a) (term-grows b) (term-grows c) e
  term-grows (along-is a e) = along-is (term-grows a) e
  term-grows (point-is a b c d e) = point-is (term-grows a) (term-grows b) (term-grows c) (term-grows d) e
  term-grows (transp-is {c = c} w a b d e) = transp-is {c = c} (transport-still w) (term-grows a) (term-grows b) (term-grows d) e
  term-grows (start-is e) = start-is e
  term-grows (finish-is e) = finish-is e
  term-grows (meet-is a b e) = meet-is (term-grows a) (term-grows b) e
  term-grows (join-is a b e) = join-is (term-grows a) (term-grows b) e
  term-grows (opposite-is a e) = opposite-is (term-grows a) e
  term-grows (let-is a b c) = let-is (term-grows a) (term-grows b) (term-grows c)

  module _ {at : Nat → Nat} where
    value-grows : {ρ : World Γ} {v : Value} {x : Entry Γ} → Value-is means at ρ v x → Value-is means' at ρ v x
    later-grows : {ρ : World Γ} {r : Run Value} {x : Entry Γ} → Later-is means at ρ r x → Later-is means' at ρ r x
    neutral-grows : {ρ : World Γ} {n : Neutral} {x : Entry Γ} → Neutral-is means at ρ n x → Neutral-is means' at ρ n x
    unfolding-grows : {ρ : World Γ} {u : Unfolding} {x : Entry Γ} → Unfolding-is means at ρ u x → Unfolding-is means' at ρ u x
    closure-grows : {ρ : World Γ} {b : Clo} {w : Body Γ} → Closure-is means at ρ b w → Closure-is means' at ρ b w
    line-grows : {ρ : World Γ} {b : Line} {x : Entry (Γ ▷I)} → Line-is means at ρ b x → Line-is means' at ρ b x
    values-grow : {ρ : World Γ} {vs : List Value} {S : Entries Γ} → Values-are means at ρ vs S → Values-are means' at ρ vs S

    value-grows (univ-is e) = univ-is e
    value-grows (pi-is a b e) = pi-is (value-grows a) (closure-grows b) e
    value-grows (lam-is b e) = lam-is (closure-grows b) e
    value-grows (sigma-is a b e) = sigma-is (value-grows a) (closure-grows b) e
    value-grows (tuple-is a b e) = tuple-is (value-grows a) (value-grows b) e
    value-grows (path-is w a u v e) = path-is (paths-still w) (line-grows a) (value-grows u) (value-grows v) e
    value-grows (along-is b e) = along-is (line-grows b) e
    value-grows (dim-is p e) = dim-is p e
    value-grows (neutral-is {NVar _} {Rigid} n u c) = neutral-is (neutral-grows n) (unfolding-grows u) c
    value-grows (neutral-is {NConst _ _} n u c) = neutral-is (neutral-grows n) (unfolding-grows u) unit
    value-grows (neutral-is {NApp _ _ _} n u c) = neutral-is (neutral-grows n) (unfolding-grows u) unit
    value-grows (neutral-is {NFst _} n u c) = neutral-is (neutral-grows n) (unfolding-grows u) unit
    value-grows (neutral-is {NSnd _} n u c) = neutral-is (neutral-grows n) (unfolding-grows u) unit
    value-grows (neutral-is {NPApp _ _ _ _} n u c) = neutral-is (neutral-grows n) (unfolding-grows u) unit
    value-grows (neutral-is {NTransp _ _ _ _} n u c) = neutral-is (neutral-grows n) (unfolding-grows u) unit
    value-grows (lazy-is r) = lazy-is (later-grows r)

    later-grows (done-is v) = done-is (value-grows v)
    later-grows refused-is = refused-is
    later-grows stuck-is = stuck-is

    neutral-grows (var-is e e') = var-is e e'
    neutral-grows (const-is known e) = const-is (still-known known) (trans e (cong (moved ε) (grows known _)))
    neutral-grows (app-is n u e) = app-is (neutral-grows n) (value-grows u) e
    neutral-grows (fst-is n e) = fst-is (neutral-grows n) e
    neutral-grows (snd-is n e) = snd-is (neutral-grows n) e
    neutral-grows (point-is n u v p e) = point-is (neutral-grows n) (value-grows u) (value-grows v) p e

    neutral-grows (transp-is {c = c} w a p u e) = transp-is {c = c} (transport-still w) (line-grows a) p (value-grows u) e

    unfolding-grows rigid-is = rigid-is
    unfolding-grows (unfolds-is r) = unfolds-is (later-grows r)

    closure-grows (closure-is vs l t e) = closure-is (values-grow vs) l (term-grows t) e
    closure-grows (afterward-is b h e) = afterward-is (closure-grows b) h e
    closure-grows (applied-is v e) = applied-is (value-grows v) e
    closure-grows (applied-too-is v e) = applied-too-is (value-grows v) e

    closure-grows (carried-is {A = A} {B} {s} {c = c} w a b p v h e) = carried-is {A = A} {B} {s} {c = c} (transport-still w) (value-grows a) (closure-grows b) p (value-grows v) h e

    line-grows (line-is vs l t e) = line-is (values-grow vs) l (term-grows t) e
    line-grows (afterward-is b h e) = afterward-is (line-grows b) h e
    line-grows (abstracted-is v h e) = abstracted-is (value-grows v) h e

    values-grow [] = []
    values-grow (v ∷ vs) = value-grows v ∷ values-grow vs
