import Cubes.Decisions

module Valued.Computed (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Cubes.KanArrows Variables using (yo; yo-self; to-yo)
open import Cubes.MovesEqual Variables
open import Model.Sorts using (Σω; _,_)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Cubes Variables
open import Valued.Sides Variables
open import Valued.Operations Variables
open import Valued.Terms Variables
open import Valued.Kept Variables decisions
open import Valued.SameMoves Variables decisions

from-value : (A : Tyᵛ (yoᵛ Ψ) i) (s t : Tmᵛ (yoᵛ Ψ) A) (e : ⌊ t ⌋ᵗ ≡ ⌊ s ⌋ᵗ) → atᵛ A s ≡ along A t e → s ≡ω t
from-value A s t e h = transω (symω (tm-at A s)) (transω (again h) (tm-along A t e))
  where
  again : ∀ {v w : Holdsᵛ A ⌊ s ⌋ᵗ} → v ≡ w → tmᵛ A ⌊ s ⌋ᵗ v ≡ω tmᵛ A ⌊ s ⌋ᵗ w
  again refl = refl

same-moves-move : {T : Tyᵛ (yoᵛ Ψ) i} {M N : Moves (saysᵛ T)} (e : M ≡ N) → ∀ Φ ρ r c h h' t tᴹ → move M Φ ρ r c h t tᴹ ≡ move N Φ ρ r c h' t tᴹ
same-moves-move refl Φ ρ r c h h' t tᴹ = refl

same-moves-join : {T : Tyᵛ (yoᵛ Ψ) i} {M N : Moves (saysᵛ T)} (e : M ≡ N) → ∀ Φ ρ B → join M Φ ρ B ≡ join N Φ ρ B
same-moves-join refl Φ ρ B = refl

same-moves-still : {T : Tyᵛ (yoᵛ Ψ) i} {M N : Moves (saysᵛ T)} (e : M ≡ N) → ∀ Φ ρ → still N Φ ρ → still M Φ ρ
same-moves-still refl Φ ρ h = h
-- Transport in a type that was given with operations is what they say.
module _ (K : Kan (yoᵛ Ψ) i) (O : Operations (type-of K)) (e : movesᵛ K ≡ moves-from O) where
  transp-by : ∀ Φ ρ r (h : Reached O Φ ρ r) (k : Unchangingᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r) (t : Tmᵛ (yoᵛ Φ) (type-of K [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ)) →
    transpᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r k t refl ≡ω carriedᵒ O Φ ρ r h t
  transp-by Φ ρ r h k t = transω (congω (λ (x : Tmᵛ (yoᵛ Φ) (type-of K [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ)) → transpᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r k x refl) (symω (tm-at _ t)))
    (transω (from-value (type-of K [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ) _ (carriedᵒ O Φ ρ r h t') (carried-syn O Φ ρ r h t' c)
      (trans (sym (move-value K Φ ρ r c (λ Φ' δ f → same-moves-still {T = type-of K} e Φ' (ρ ∘ (δ ↑I)) (h Φ' δ f)) k ⌊ t ⌋ᵗ (atᵛ _ t))) (same-moves-move {T = type-of K} e Φ ρ r c _ h ⌊ t ⌋ᵗ (atᵛ _ t))))
      (congω (carriedᵒ O Φ ρ r h) (tm-at _ t)))
    where
    c = syn-unchanging {A = K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ} {r} k
    t' = tmᵛ (type-of K [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) ⌊ t ⌋ᵗ (atᵛ _ t)
-- The sides and the base of a composition over a cube, given by their values
opaque
  unfolding sidesᵛ atᵛ onᵛ

  side-values : (A : Tyᵛ (yoᵛ Ψ) i) (s : Int (cube Ψ ▷I)) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) → Sides (saysᵛ A) s ⌊ u ⌋ᵗ
  side (side-values A s u) Φ ρ f = atᵛ (A [ onᵛ (pI ∘ ρ) ]ᵛᵀ) (u [ _,Fᵛ_ {r = s} (onᵛ {yoᵛ Φ} (pI ∘ ρ) ,Iᵛ qI [ ρ ]I) f ]ᵛ refl)
  side-shift (side-values A s u) Φ ρ f Φ' δ = at-shift {A = A [ onᵛ (pI ∘ ρ) ]ᵛᵀ} (u [ _,Fᵛ_ {r = s} (onᵛ {yoᵛ Φ} (pI ∘ ρ) ,Iᵛ qI [ ρ ]I) f ]ᵛ refl) δ

  sides-are : (A : Tyᵛ (yoᵛ Ψ) i) (s : Int (cube Ψ ▷I)) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) → sidesᵛ A s ⌊ u ⌋ᵗ (side-values A s u) refl ≡ω u
  sides-are A s u = refl
  base-values : (A : Tyᵛ (yoᵛ Ψ) i) (a : Tmᵛ (yoᵛ Ψ) A) → Good (saysᵛ A) ⌊ a ⌋ᵗ
  val (base-values A a) Φ ρ = atᵛ (A [ onᵛ ρ ]ᵛᵀ) (a [ onᵛ ρ ]ᵛ refl)
  val-shift (base-values A a) Φ ρ Φ' δ = at-shift {A = A [ onᵛ ρ ]ᵛᵀ} (a [ onᵛ ρ ]ᵛ refl) δ

  base-is : (A : Tyᵛ (yoᵛ Ψ) i) (a : Tmᵛ (yoᵛ Ψ) A) → baseᵛ A ⌊ a ⌋ᵗ (base-values A a) ≡ω a
  base-is A a = refl
  values-meet : (A : Tyᵛ (yoᵛ Ψ) i) {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) (A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Ψ) A) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) →
    Meets (saysᵛ A) {r} c (side-values A s u) (base-values A a) (same-terms b)
  values-meet A {r} {s} c u a b Φ ρ f = meet (A [ onᵛ ρ ]ᵛᵀ) (congω (λ (x : Tmᵛ (yoᵛ _ ▷Fᵛ r) (A [ pFᵛ {r = r} ]ᵛᵀ)) → x [ _,Fᵛ_ {r = r} (onᵛ ρ) f ]ᵛ refl) b) (cong (λ v → v [ ρ ,F f ] refl) (same-terms b))
    where
    meet : ∀ {Φ i} (B : Tyᵛ (yoᵛ Φ) i) {x y : Tmᵛ (yoᵛ Φ) B} → x ≡ω y → (e : ⌊ x ⌋ᵗ ≡ ⌊ y ⌋ᵗ) → carry₀ (λ v _ → Holdsᵛ B v) (atᵛ B x) e ≡ atᵛ B y
    meet B refl e = refl
-- The same for composing
module _ (K : Kan (yoᵛ Ψ) i) (O : Operations (type-of K)) (e : movesᵛ K ≡ moves-from O) {Φ : Cube} (ρ : Φ ⇒ Ψ) where
  private
    T : Tyᵛ (yoᵛ Φ) i
    T = type-of K [ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ
    Sided : Int (cube Φ ▷I) → Setω
    Sided s = Tmᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (type-of K [ onᵛ {yoᵛ Φ ▷Iᵛ ▷Fᵛ s} (ρ ∘ pI ∘ pF) ]ᵛᵀ)

  comp-by : ∀ {r s} (c : s ≡ r [ pI ]I) (u : Sided s) (a : Tmᵛ (yoᵛ Φ) T) (b : Starts (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {r} {s} c u a) →
    compᵛ (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {r} {s} c u a b refl ≡ω joinedᵒ O Φ ρ {r} {s} c u a b
  comp-by {r} {s} c u a b = transω (again (symω (sides-are T s u)) (symω (base-is T a)))
    (transω (from-value T there (problem-of O Φ ρ box) (problem-syn O Φ ρ box) (trans (sym (join-value K Φ ρ box)) (same-moves-join {T = type-of K} e Φ ρ box)))
      (again' (sides-are T s u) (base-is T a)))
    where
    box : Open (saysᵛ (type-of K) ∥ ρ)
    box = open-box {reached = r} {s} c (side-values T s u) (base-values T a) (same-terms b) (values-meet T {r} {s} c u a b)
    there : Tmᵛ (yoᵛ Φ) T
    there = compᵛ (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {reached box} {along-sides box} (face-stays box) (sidesᵛ T (along-sides box) (sides-term box) (all-sides box) refl) (baseᵛ T (base-term box) (base box))
      (meetsᵛ T {reached box} (face-stays box) (all-sides box) (base box) (start-agrees box) (start-meets box)) refl
    again : ∀ {u u' : Sided s} {a a' : Tmᵛ (yoᵛ Φ) T} → u ≡ω u' → a ≡ω a' → {b : Starts (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {r} {s} c u a} {b' : Starts (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {r} {s} c u' a'} →
      compᵛ (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {r} {s} c u a b refl ≡ω compᵛ (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {r} {s} c u' a' b' refl
    again refl refl = refl
    again' : ∀ {u u' : Sided s} {a a' : Tmᵛ (yoᵛ Φ) T} → u ≡ω u' → a ≡ω a' → {b : Starts (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {r} {s} c u a} {b' : Starts (K [ onᵛ {yoᵛ Φ} ρ ]ᴷᵛ) {r} {s} c u' a'} → joinedᵒ O Φ ρ {r} {s} c u a b ≡ω joinedᵒ O Φ ρ {r} {s} c u' a' b'
    again' refl refl = refl
