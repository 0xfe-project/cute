open import Cubes.Decisions

module Moving.NumberCompositions (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Kan
open import Model.Sorts using (Σω; _,_; fstω)
open import Cubes.Base using (value; Elem; tm-equal)
open import Cubes.KanTypes using (raw)
open import Cubes.Recursion using (Number; su-number)
open import Cubes.Numbers using (ℕᶜ)
import Cubes.Splits
import Cubes.Contexts
open import Moving.Base
open import Moving.Whole
open import Moving.Said
open import Moving.Faces decisions
open import Moving.Numbers decisions
open import Moving.Compositions decisions
open import Cubes.KanNumbers decisions using (module Sides; carried-su)
open import Model.Numbers sorts substitutions contexts
open Numbers numbers
open import Valued.Contexts using (Whole-ty; Whole-tm; Tmᵛ; both; pIᵛ; _∘ᵛ_; ⌊_⌋ᵗ; _[_]ᵛ_)
open import Valued.Faces using (pFᵛ)
open import Valued.Moves using (type-of; transpᵛ; Whole-kan)
open import Valued.Joins using (compᵛ; sides-startᵛ; same-terms)
open import Valued.Numbers using (ℕᵛ)
open import Valued.JoinedNumbers decisions using (joinᴺ)
open import Valued.NumberType decisions using (ℕᴷ; ℕᴷ-type)
open import Valued.Packing using (pack)
open import Valued.Sides using (sidesᵛ)
open import Model.Places sorts substitutions contexts
open Places places
open import Model.Faces sorts substitutions contexts places
open Faces faces
open import Model.Compositions sorts substitutions contexts places faces numbers hiding (Starts)
import Model.Compositions sorts substitutions contexts places faces numbers as C

opaque
  unfolding comp-with compᵛ ℕᴷ joinᴺ pack sidesᵛ whole-ℕ

  -- A composition of numbers has the value of its base.
  value-is-base : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ ℕ-with a) (k : C.Starts rᴹ sᴹ) (n : Aside ℕ-with rᴹ sᴹ {fstω c} k) (b : Meets ℕ-with rᴹ sᴹ (fstω c) uᴹ aᴹ k n) →
    ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (e : a [ γ ] refl ≡ comp {A = ℕ} {r} {s} (fstω c) u a (fstω b) refl [ γ ] refl) →
    value (comp-with ℕ-with ℕ-with rᴹ sᴹ c uᴹ aᴹ k n b refl) Ψ γ x ≡ carry₀ (λ v _ → Number Ψ v) (value aᴹ Ψ γ x) e
  value-is-base rᴹ sᴹ c uᴹ aᴹ k n b Ψ γ x e = refl

  comp-with-ze : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {X : Ty Γ zero} {Xᴷ : Tyᴹ Γᴹ zero X} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (x : ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ is ℕ-with) (y : ℕ-with is ℕ-with) (k : C.Starts rᴹ sᴹ) (n : Aside ℕ-with rᴹ sᴹ {fstω c} k)
    (b : Meets ℕ-with rᴹ sᴹ (fstω c) (zeᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} x) (zeᴹ {Xᴹ = ℕ-with} y) k n) (e : Xᴷ is ℕ-with) →
    comp-with ℕ-with Xᴷ rᴹ sᴹ c (zeᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} x) (zeᴹ {Xᴹ = ℕ-with} y) k n b e ≡ω zeᴹ {Xᴹ = Xᴷ} e
  comp-with-ze rᴹ sᴹ c x y k n b refl = tm-equal _ _ λ Ψ γ g → value-is-base {u = ze refl} {a = ze refl} rᴹ sᴹ c (zeᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} x) (zeᴹ {Xᴹ = ℕ-with} y) k n b Ψ γ g refl

  comp-with-su : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {X : Ty Γ zero} {Xᴷ : Tyᴹ Γᴹ zero X} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (i : ℕ-with is ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ [ idᴹ ]Tᴹ) (aᴹ : Tmᴹ Γᴹ ℕ-with a)
    (x : ℕ-with [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ is ℕ-with) (y : ℕ-with is ℕ-with) (k : C.Starts rᴹ sᴹ) (n : Aside ℕ-with rᴹ sᴹ {fstω c} k)
    (b : Meets ℕ-with rᴹ sᴹ (fstω c) (suᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} (_[_]ᴹ_ {Aᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = ℕ-with} uᴹ idᴹ i) x) (suᴹ {Xᴹ = ℕ-with} aᴹ y) k n)
    (b' : Meets ℕ-with rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴷ is ℕ-with) →
    comp-with ℕ-with Xᴷ rᴹ sᴹ c (suᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} (_[_]ᴹ_ {Aᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = ℕ-with} uᴹ idᴹ i) x) (suᴹ {Xᴹ = ℕ-with} aᴹ y) k n b e
      ≡ω suᴹ {Xᴹ = Xᴷ} (comp-with ℕ-with ℕ-with rᴹ sᴹ c uᴹ aᴹ k n b' refl) e
  comp-with-su {r = r} {s} {u} {a} rᴹ sᴹ c uᴹ i aᴹ x y k n b b' refl = tm-equal _ _ λ Ψ γ g →
    let e = Sides.base-is-composed {r = r} {s} (fstω c) (fstω b') uᴹ aᴹ Ψ γ g in
    trans (value-is-base {u = su u refl} {a = su a refl} rᴹ sᴹ c (suᴹ {Xᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} (_[_]ᴹ_ {Aᴹ = ℕ-with [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = ℕ-with} uᴹ idᴹ i) x) (suᴹ {Xᴹ = ℕ-with} aᴹ y) k n b Ψ γ g (cong (λ t → su t refl) e))
      (trans (carried-su (value aᴹ Ψ γ g) e) (cong su-number (sym (value-is-base rᴹ sᴹ c uᴹ aᴹ k n b' Ψ γ g e))))

compositions : Compositions
compositions = record
  { compᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} {rᴹ} {sᴹ} c uᴹ aᴹ k n b e → comp-with Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e
  ; comp[]ᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} {rᴹ} {sᴹ} c uᴹ aᴹ k n b e {σᴹ = σᴹ} {Yᴹ = Yᴷ} e' c' l v k' n' b' e'' → comp-with-[] Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e σᴹ Yᴷ e' c' l v k' n' b' e''
  ; comp-reachedᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} {rᴹ} {sᴹ} c uᴹ aᴹ k n b e f l e' → comp-with-reached Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e f l e'
  ; comp-zeᴹ = λ {Xᴹ = Xᴷ} {rᴹ} {sᴹ} c x y k n b e → comp-with-ze {Xᴷ = Xᴷ} rᴹ sᴹ c x y k n b e
  ; comp-suᴹ = λ {Xᴹ = Xᴷ} {rᴹ} {sᴹ} c uᴹ i aᴹ x y k n b b' e → comp-with-su {Xᴷ = Xᴷ} rᴹ sᴹ c uᴹ i aᴹ x y k n b b' e
  }
