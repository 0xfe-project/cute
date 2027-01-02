import Cubes.Decisions

module Moving.NumberCompositions (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Kan
open import Model.Sorts using (Σω; _,_; fstω)
open import Cubes.Base Variables using (value; values; Elem; tm-equal)
open import Cubes.KanTypes Variables using (raw)
open import Cubes.Recursion Variables using (Number; su-number; Numbers-over)
open import Cubes.Numbers Variables using (ℕᶜ)
import Cubes.Splits
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
open import Moving.Faces Variables decisions
open import Moving.Numbers Variables decisions
open import Moving.Compositions Variables decisions
open import Cubes.NumberMoves Variables decisions using (number-type)
open import Cubes.KanNumbers Variables decisions using (number-known?; all-known; join-numbers; join-numbers-ze; join-numbers-su)
open import Cubes.Joining Variables decisions using (SidesOf; with-base; its-sides; along-at; sides-at-face)
open import Cubes.Kan Variables using (side)
open import Cubes.Regions Variables using (true)
open import Cubes.Corners Variables decisions using (true-on-face)
open import Cubes.KanJoin Variables using (problem)
open import Model.Numbers sorts substitutions contexts
open Numbers numbers
open import Valued.Contexts Variables using (Whole-ty; Whole-tm; Tmᵛ; both; pIᵛ; _∘ᵛ_; ⌊_⌋ᵗ; _[_]ᵛ_)
open import Valued.Faces Variables using (pFᵛ)
open import Valued.Moves Variables using (type-of; transpᵛ; Whole-kan)
open import Valued.Joins Variables using (compᵛ; sides-startᵛ; same-terms)
open import Valued.Numbers Variables using (ℕᵛ)
open import Valued.NumberType Variables decisions using (ℕᴷ; ℕᴷ-type)
open import Valued.Sides Variables using (sidesᵛ)
open import Model.Places sorts substitutions contexts
open Places places
open import Model.Faces sorts substitutions contexts places
open Faces faces
open import Model.Compositions sorts substitutions contexts places faces numbers hiding (Starts)
import Model.Compositions sorts substitutions contexts places faces numbers as C

each-known : ∀ {Ψ a g} (O : SidesOf (Numbers-over Ψ) a g) → (∀ Φ ρ f → number-known? (side (sides-at-face O) Φ ρ f) ≡ true) → all-known O ≡ true
each-known O = true-on-face (along-at O) λ Φ ρ f → number-known? (side (sides-at-face O) Φ ρ f)

-- The sides and the base of a composition of numbers, over a cube
numbers-over : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
  (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ ℕ-with a) (k : C.Starts rᴹ sᴹ) (n : Aside ℕ-with rᴹ sᴹ {fstω c} k) (b : Meets ℕ-with rᴹ sᴹ (fstω c) uᴹ aᴹ k n) →
  ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → SidesOf (Numbers-over Ψ) (a [ γ ] refl) (values aᴹ x)
numbers-over {r = r} {s} {u} rᴹ sᴹ c uᴹ aᴹ k n b Ψ γ x =
  its-sides (problem number-type {r} {s} (fstω c) uᴹ aᴹ (fstω b) b x)

opaque
  unfolding comp-with compᵛ ℕᴷ sidesᵛ whole-ℕ

  composition-value : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ ℕ-with a) (k : C.Starts rᴹ sᴹ) (n : Aside ℕ-with rᴹ sᴹ {fstω c} k) (b : Meets ℕ-with rᴹ sᴹ (fstω c) uᴹ aᴹ k n) →
    ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → value (comp-with ℕ-with ℕ-with rᴹ sᴹ c uᴹ aᴹ k n b refl) Ψ γ x ≡ join-numbers (with-base (numbers-over rᴹ sᴹ c uᴹ aᴹ k n b Ψ γ x))
  composition-value rᴹ sᴹ c uᴹ aᴹ k n b Ψ γ x = refl

  comp-with-ze : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {X : Ty Γ zero} {Xᴷ : Tyᴹ Γᴹ zero X} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (x : ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ is ℕ-with) (y : ℕ-with is ℕ-with) (k : C.Starts rᴹ sᴹ) (n : Aside ℕ-with rᴹ sᴹ {fstω c} k)
    (b : Meets ℕ-with rᴹ sᴹ (fstω c) (zeᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} x) (zeᴹ {Xᴹ = ℕ-with} y) k n) (e : Xᴷ is ℕ-with) →
    comp-with ℕ-with Xᴷ rᴹ sᴹ c (zeᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} x) (zeᴹ {Xᴹ = ℕ-with} y) k n b e ≡ω zeᴹ {Xᴹ = Xᴷ} e
  comp-with-ze rᴹ sᴹ c x y k n b refl = tm-equal _ _ λ Ψ γ g →
    let O = numbers-over {u = ze refl} {a = ze refl} rᴹ sᴹ c (zeᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} x) (zeᴹ {Xᴹ = ℕ-with} y) k n b Ψ γ g in
    trans (composition-value {u = ze refl} {a = ze refl} rᴹ sᴹ c (zeᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} x) (zeᴹ {Xᴹ = ℕ-with} y) k n b Ψ γ g)
      (join-numbers-ze O (each-known O λ Φ ρ f → refl))

  comp-with-su : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {X : Ty Γ zero} {Xᴷ : Tyᴹ Γᴹ zero X} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (i : ℕ-with is ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ [ idᴹ ]Tᴹ) (aᴹ : Tmᴹ Γᴹ ℕ-with a)
    (x : ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ is ℕ-with) (y : ℕ-with is ℕ-with) (k : C.Starts rᴹ sᴹ) (n : Aside ℕ-with rᴹ sᴹ {fstω c} k)
    (b : Meets ℕ-with rᴹ sᴹ (fstω c) (suᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} (_[_]ᴹ_ {Aᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = ℕ-with} uᴹ idᴹ i) x) (suᴹ {Xᴹ = ℕ-with} aᴹ y) k n)
    (b' : Meets ℕ-with rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴷ is ℕ-with) →
    comp-with ℕ-with Xᴷ rᴹ sᴹ c (suᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} (_[_]ᴹ_ {Aᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = ℕ-with} uᴹ idᴹ i) x) (suᴹ {Xᴹ = ℕ-with} aᴹ y) k n b e
      ≡ω suᴹ {Xᴹ = Xᴷ} (comp-with ℕ-with ℕ-with rᴹ sᴹ c uᴹ aᴹ k n b' refl) e
  comp-with-su {r = r} {s} {u} {a} rᴹ sᴹ c uᴹ i aᴹ x y k n b b' refl = tm-equal _ _ λ Ψ γ g →
    let O = numbers-over {u = su u refl} {a = su a refl} rᴹ sᴹ c (suᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} (_[_]ᴹ_ {Aᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = ℕ-with} uᴹ idᴹ i) x) (suᴹ {Xᴹ = ℕ-with} aᴹ y) k n b Ψ γ g in
    trans (composition-value {u = su u refl} {a = su a refl} rᴹ sᴹ c (suᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} (_[_]ᴹ_ {Aᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = ℕ-with} uᴹ idᴹ i) x) (suᴹ {Xᴹ = ℕ-with} aᴹ y) k n b Ψ γ g)
      (trans (join-numbers-su {g = values aᴹ g} O (each-known O λ Φ ρ f → refl)) (cong su-number (sym (composition-value rᴹ sᴹ c uᴹ aᴹ k n b' Ψ γ g))))

compositions : Compositions
compositions = record
  { compᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} {rᴹ} {sᴹ} c uᴹ aᴹ k n b e → comp-with Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e
  ; comp[]ᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} {rᴹ} {sᴹ} c uᴹ aᴹ k n b e {σᴹ = σᴹ} {Yᴹ = Yᴷ} e' c' l v k' n' b' e'' → comp-with-[] Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e σᴹ Yᴷ e' c' l v k' n' b' e''
  ; comp-reachedᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} {rᴹ} {sᴹ} c uᴹ aᴹ k n b e f l e' → comp-with-reached Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e f l e'
  ; comp-zeᴹ = λ {Xᴹ = Xᴷ} {rᴹ} {sᴹ} c x y k n b e → comp-with-ze {Xᴷ = Xᴷ} rᴹ sᴹ c x y k n b e
  ; comp-suᴹ = λ {Xᴹ = Xᴷ} {rᴹ} {sᴹ} c uᴹ i aᴹ x y k n b b' e → comp-with-su {Xᴷ = Xᴷ} rᴹ sᴹ c uᴹ i aᴹ x y k n b b' e
  }
