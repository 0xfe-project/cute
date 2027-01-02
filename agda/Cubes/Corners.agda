import Cubes.Decisions

module Cubes.Corners (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Cubes.Cube Variables
open import Cubes.Decisions Variables
open Decisions decisions
open import Cubes.Impossible Variables
open import Cubes.Regions Variables using (Bool; true; false; Whether; it-is; it-is-not; whether)
open import Covered Variables using (both; left; right)

infixr 7 _and_
_and_ : Bool → Bool → Bool
true and b = b
false and b = false

first-and : ∀ {a b} → a and b ≡ true → a ≡ true
first-and {true} e = refl

second-and : ∀ {a b} → a and b ≡ true → b ≡ true
second-and {true} e = e

both-and : ∀ {a b} → a ≡ true → b ≡ true → a and b ≡ true
both-and refl e = e

no-and : ∀ {a b} {Q : Prop} → ((a ≡ true → ⊥ᵖ) → Q) → ((b ≡ true → ⊥ᵖ) → Q) → (a and b ≡ true → ⊥ᵖ) → Q
no-and {true} f g no = g no
no-and {false} f g no = f no

-- A question about a cube is asked at its corners: there every place is an end or stays in the cube.
at-corners : ∀ Ψ → (∀ Φ → Φ ⇒ Ψ → Bool) → Bool
at-corners ∙ P = P ∙ id
at-corners (Ψ +) P = at-corners Ψ (λ Φ γ → P Φ (γ ,I start)) and at-corners Ψ (λ Φ γ → P Φ (γ ,I finish)) and at-corners Ψ (λ Φ γ → P (Φ +) (γ ↑I))
at-corners (Ψ & A [ o ]) P = at-corners Ψ (λ Φ γ → P (Φ & A [ γ ]T [ o ]) (γ ↑))

everywhere-true : ∀ Ψ {P} → (∀ Φ (γ : Φ ⇒ Ψ) → P Φ γ ≡ true) → at-corners Ψ P ≡ true
everywhere-true ∙ h = h ∙ id
everywhere-true (Ψ +) h = both-and (everywhere-true Ψ λ Φ γ → h Φ (γ ,I start)) (both-and (everywhere-true Ψ λ Φ γ → h Φ (γ ,I finish)) (everywhere-true Ψ λ Φ γ → h (Φ +) (γ ↑I)))
everywhere-true (Ψ & A [ o ]) h = everywhere-true Ψ λ Φ γ → h (Φ & A [ γ ]T [ o ]) (γ ↑)

-- If the answer is no, it is no at some corner.
somewhere-not : ∀ Ψ {P} {Q : Prop} → (∀ Φ (γ : Φ ⇒ Ψ) → (P Φ γ ≡ true → ⊥ᵖ) → Q) → (at-corners Ψ P ≡ true → ⊥ᵖ) → Q
somewhere-not ∙ h = h ∙ id
somewhere-not (Ψ +) h = no-and (somewhere-not Ψ λ Φ γ → h Φ (γ ,I start)) (no-and (somewhere-not Ψ λ Φ γ → h Φ (γ ,I finish)) (somewhere-not Ψ λ Φ γ → h (Φ +) (γ ↑I)))
somewhere-not (Ψ & A [ o ]) h = somewhere-not Ψ λ Φ γ → h (Φ & A [ γ ]T [ o ]) (γ ↑)

-- Every replacement goes through a corner. A place is put at an end there only if the replacement puts it at that end.
record Corner {Ψ Φ : Cube} (σ : Φ ⇒ Ψ) : Set where
  constructor corner
  field
    {there} : Cube
    to-corner : there ⇒ Ψ
    from-corner : Φ ⇒ there
    goes-there : to-corner ∘ from-corner ≡ σ
open Corner public

data End {Φ : Cube} (k : Int (cube Φ)) : Set where
  at-start : k ≡ start → End k
  at-finish : k ≡ finish → End k
  between : (k ≡ start → ⊥ᵖ) → (k ≡ finish → ⊥ᵖ) → End k

end-of : ∀ {Φ} (k : Int (cube Φ)) → End k
end-of {Φ} k = by (decide Φ k) (decide Φ (opposite k))
  where
  by : Reached? k → Reached? (opposite k) → End k
  by (is-reached f) _ = at-finish f
  by (not-reached _) (is-reached f) = at-start (cong opposite f)
  by (not-reached n) (not-reached m) = between (λ e → m (cong opposite e)) n

with-place : ∀ {Ψ Φ} {σ : Φ ⇒ Ψ +} → Corner (pI ∘ σ) → End (qI [ σ ]I) → Corner σ
with-place {σ = σ} (corner c τ e) (at-start k) = corner (c ,I start) τ (trans (cong (_,I start) e) (cong ((pI ∘ σ) ,I_) (sym k)))
with-place {σ = σ} (corner c τ e) (at-finish k) = corner (c ,I finish) τ (trans (cong (_,I finish) e) (cong ((pI ∘ σ) ,I_) (sym k)))
with-place {σ = σ} (corner c τ e) (between _ _) = corner {there = _ +} (c ↑I) (τ ,I (qI [ σ ]I)) (cong (_,I (qI [ σ ]I)) e)

with-variable : ∀ {Ψ Φ} {A : Ty (cube Ψ) i} {o} {σ : Φ ⇒ Ψ & A [ o ]} → Corner {Ψ} (p ∘ σ) → Corner {Ψ & A [ o ]} σ
with-variable {Ψ = Ψ} {A = A} {o} {σ} (corner {there = Φ} c τ e) = corner {there = Φ & A [ c ]T [ o ]} (c ↑) (τ , q refl [ σ ] cong (A [_]T) e [ refl ]) (again e)
  where
  again : ∀ {δ} (e : δ ≡ p ∘ σ) → _≡_ {A = Sub _ (cube Ψ ▷ A)} (δ , (q refl [ σ ] cong (A [_]T) e) [ refl ]) σ
  again refl = refl

corner-of : ∀ Ψ {Φ} (σ : Φ ⇒ Ψ) → Corner σ
corner-of ∙ σ = corner id σ refl
corner-of (Ψ +) σ = with-place (corner-of Ψ (pI ∘ σ)) (end-of (qI [ σ ]I))
corner-of (Ψ & A [ o ]) σ = with-variable {A = A} {o} {σ} (corner-of Ψ (p ∘ σ))

true-at-corner : ∀ Ψ {P} → at-corners Ψ P ≡ true → ∀ {Φ} (σ : Φ ⇒ Ψ) → P (there (corner-of Ψ σ)) (to-corner (corner-of Ψ σ)) ≡ true
true-at-corner ∙ h σ = h
true-at-corner (Ψ +) {P} h σ = by (end-of (qI [ σ ]I))
  where
  c = corner-of Ψ (pI ∘ σ)
  by : (k : End (qI [ σ ]I)) → P (there (with-place {σ = σ} c k)) (to-corner (with-place {σ = σ} c k)) ≡ true
  by (at-start _) = true-at-corner Ψ (first-and h) (pI ∘ σ)
  by (at-finish _) = true-at-corner Ψ (first-and (second-and {at-corners Ψ (λ Φ γ → P Φ (γ ,I start))} h)) (pI ∘ σ)
  by (between _ _) = true-at-corner Ψ (second-and {at-corners Ψ (λ Φ γ → P Φ (γ ,I finish))} (second-and {at-corners Ψ (λ Φ γ → P Φ (γ ,I start))} h)) (pI ∘ σ)
true-at-corner (Ψ & A [ o ]) h σ = true-at-corner Ψ h (p ∘ σ)

-- A replacement that reaches a face goes through a corner that reaches it.
corner-reaches : ∀ Ψ {r : Int (cube Ψ)} → Shaped Ψ r → ∀ {Φ} (σ : Φ ⇒ Ψ) → r [ σ ]I ≡ finish → r [ to-corner (corner-of Ψ σ) ]I ≡ finish
corner-reaches Ψ start-shaped {Φ} σ f = no-proof (ends-apart Φ f)
corner-reaches Ψ finish-shaped σ f = refl
corner-reaches (Ψ +) newest-shaped {Φ} σ f = by (end-of (qI [ σ ]I))
  where
  by : (k : End (qI [ σ ]I)) → qI [ to-corner (with-place {σ = σ} (corner-of Ψ (pI ∘ σ)) k) ]I ≡ finish
  by (at-start e) = no-proof (ends-apart Φ (trans (sym e) f))
  by (at-finish _) = refl
  by (between _ n) = no-proof (n f)
corner-reaches (Ψ +) opposite-shaped {Φ} σ f = by (end-of (qI [ σ ]I))
  where
  by : (k : End (qI [ σ ]I)) → opposite (qI [ to-corner (with-place {σ = σ} (corner-of Ψ (pI ∘ σ)) k) ]I) ≡ finish
  by (at-start _) = refl
  by (at-finish e) = no-proof (ends-apart Φ (trans (sym (cong opposite e)) f))
  by (between n _) = no-proof (n (cong opposite f))
corner-reaches (Ψ +) (older-shaped {r = r} k) σ f = by (end-of (qI [ σ ]I))
  where
  by : (k : End (qI [ σ ]I)) → r [ pI ∘ to-corner (with-place {σ = σ} (corner-of Ψ (pI ∘ σ)) k) ]I ≡ finish
  by (at-start _) = corner-reaches Ψ {r} k (pI ∘ σ) f
  by (at-finish _) = corner-reaches Ψ {r} k (pI ∘ σ) f
  by (between _ _) = cong (_[ pI ]I) (corner-reaches Ψ {r} k (pI ∘ σ) f)
corner-reaches (Ψ & A [ o ]) (under-shaped {r = r} k) σ f = cong (_[ p ]I) (corner-reaches Ψ {r} k (p ∘ σ) f)
corner-reaches Ψ (union-shaped {r = r} {s} k l) {Φ} σ f = by (which Φ (r [ σ ]I) (s [ σ ]I) f)
  where
  c = to-corner (corner-of Ψ σ)
  by : Which (r [ σ ]I) (s [ σ ]I) → r [ c ]I ∪ s [ c ]I ≡ finish
  by (by-first f) = cong (_∪ s [ c ]I) (corner-reaches Ψ {r} k σ f)
  by (by-second f) = cong (r [ c ]I ∪_) (corner-reaches Ψ {s} l σ f)
corner-reaches Ψ (meet-shaped {r = r} {s} k l) σ f =
  both {r = r [ c ]I} {s [ c ]I} (corner-reaches Ψ {r} k σ (left {r = r [ σ ]I} {s [ σ ]I} f)) (corner-reaches Ψ {s} l σ (right {r = r [ σ ]I} {s [ σ ]I} f))
  where
  c = to-corner (corner-of Ψ σ)

-- A question about everything that reaches a face
module _ {Ψ : Cube} (s : Int (cube Ψ)) (P : ∀ Φ (ρ : Φ ⇒ Ψ) → s [ ρ ]I ≡ finish → Bool) where
  if-reached : ∀ Φ (ρ : Φ ⇒ Ψ) → Reached? (s [ ρ ]I) → Bool
  if-reached Φ ρ (is-reached f) = P Φ ρ f
  if-reached Φ ρ (not-reached _) = true

  on-whole-face : Bool
  on-whole-face = at-corners Ψ λ Φ ρ → if-reached Φ ρ (decide Φ (s [ ρ ]I))

  true-on-face : (∀ Φ (ρ : Φ ⇒ Ψ) f → P Φ ρ f ≡ true) → on-whole-face ≡ true
  true-on-face h = everywhere-true Ψ λ Φ ρ → by (decide Φ (s [ ρ ]I))
    where
    by : ∀ {Φ} {ρ : Φ ⇒ Ψ} (d : Reached? (s [ ρ ]I)) → if-reached Φ ρ d ≡ true
    by {Φ} {ρ} (is-reached f) = h Φ ρ f
    by (not-reached _) = refl

  not-on-face : {Q : Prop} → (∀ Φ (ρ : Φ ⇒ Ψ) f → (P Φ ρ f ≡ true → ⊥ᵖ) → Q) → (on-whole-face ≡ true → ⊥ᵖ) → Q
  not-on-face {Q} h = somewhere-not Ψ λ Φ ρ → by (decide Φ (s [ ρ ]I))
    where
    by : ∀ {Φ} {ρ : Φ ⇒ Ψ} (d : Reached? (s [ ρ ]I)) → (if-reached Φ ρ d ≡ true → ⊥ᵖ) → Q
    by {Φ} {ρ} (is-reached f) no = h Φ ρ f no
    by (not-reached _) no = no-proof (no refl)

  true-of-face : (∀ Φ (ρ : Φ ⇒ Ψ) f → P Φ ρ f ≡ true → ∀ Φ' (δ : Φ' ⇒ Φ) → P Φ' (ρ ∘ δ) (cong (_[ δ ]I) f) ≡ true) → on-whole-face ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ) f → P Φ ρ f ≡ true
  true-of-face stays h Φ ρ f = along (goes-there k) (stays (there k) (to-corner k) reached-there (by (decide (there k) (s [ to-corner k ]I)) (true-at-corner Ψ h ρ)) Φ (from-corner k))
    where
    k = corner-of Ψ ρ
    reached-there : s [ to-corner k ]I ≡ finish
    reached-there = corner-reaches Ψ (shaped Ψ s) ρ f
    by : (d : Reached? (s [ to-corner k ]I)) → if-reached (there k) (to-corner k) d ≡ true → P (there k) (to-corner k) reached-there ≡ true
    by (is-reached _) e = e
    by (not-reached n) e = no-proof (n reached-there)
    along : ∀ {σ : Φ ⇒ Ψ} {g} (e : σ ≡ ρ) → P Φ σ g ≡ true → P Φ ρ f ≡ true
    along refl e = e
