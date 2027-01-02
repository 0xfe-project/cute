module Decided (Variables : Prop) where

open import Equality
open import Syntax
open import Syntax.Always
open import Syntax.Kan
open import Syntax.NumberOperations
open import Syntax.Glued
open import Model
open import Model.Sorts
open import Induction
open import Cubes.Cube Variables
open import Cubes.Decisions Variables using (Reached?; is-reached; not-reached; Which; by-first; by-second; Decisions; Shaped; start-shaped; finish-shaped; newest-shaped; opposite-shaped; older-shaped; under-shaped; union-shaped; meet-shaped)
open import Assignments Variables
open import Covered Variables using (simple-id; two-first)
import Cubes.Decisions
import Model.Substitutions
import Model.Contexts
import Model.Places
import Model.Faces
import Model.Always

record One : Setω where
  constructor one

record Single : Set where
  constructor single

-- What is known about the places of a context, over every cube. It can be moved along replacements whose values are known.
record Conᵈ (Γ : Con) : Setω₁ where
  constructor con
  field
    on : ∀ Ψ → Sub (cube Ψ) Γ → Set
    pull : ∀ {Ψ Φ γ} {ρ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} → Known Φ Ψ ρ e → on Ψ γ → on Φ (γ ∘ ρ)
    pull-id : ∀ {Ψ γ} (k : Known Ψ Ψ id (λ y → y)) (x : on Ψ γ) → pull k x ≡ x
    pull-∘ : ∀ {Ψ Φ Ω γ} {ρ : Φ ⇒ Ψ} {δ : Ω ⇒ Φ} {e : Env Φ → Env Ψ} {d : Env Ω → Env Φ} (k : Known Φ Ψ ρ e) (l : Known Ω Φ δ d) (m : Known Ω Ψ (ρ ∘ δ) (λ y → e (d y))) (x : on Ψ γ) →
      pull l (pull k x) ≡ pull m x
open Conᵈ

nothing-known : Conᵈ ◇
nothing-known = con (λ _ _ → Single) (λ _ _ → single) (λ _ _ → refl) (λ _ _ _ _ → refl)

record Subᵈ (Δᴹ : Conᵈ Δ) (Γᴹ : Conᵈ Γ) (σ : Sub Δ Γ) : Setω where
  constructor sub
  field
    to : ∀ Ψ γ → on Δᴹ Ψ γ → on Γᴹ Ψ (σ ∘ γ)
    to-pull : ∀ {Ψ Φ γ} {ρ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} (k : Known Φ Ψ ρ e) (x : on Δᴹ Ψ γ) → to Φ (γ ∘ ρ) (pull Δᴹ k x) ≡ pull Γᴹ k (to Ψ γ x)
open Subᵈ

record Intᵈ (Γᴹ : Conᵈ Γ) (r : Int Γ) : Setω where
  constructor int
  field
    about : ∀ Ψ γ → on Γᴹ Ψ γ → Value Ψ
    shape : ∀ Ψ γ (x : on Γᴹ Ψ γ) → Shape Ψ (r [ γ ]I) (about Ψ γ x)
    about-pull : ∀ {Ψ Φ γ} {ρ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} (k : Known Φ Ψ ρ e) (x : on Γᴹ Ψ γ) → about Φ (γ ∘ ρ) (pull Γᴹ k x) ≡ λ y → about Ψ γ x (e y)
open Intᵈ

sorts : Sorts
sorts = record { Conᴹ = Conᵈ ; Subᴹ = Subᵈ ; Tyᴹ = λ _ _ _ → One ; Tmᴹ = λ _ _ _ → One ; Intᴹ = Intᵈ }

open Sorts sorts
open Model.Substitutions sorts

substitutions : Substitutions
substitutions = record
  { idᴹ = sub (λ Ψ γ x → x) (λ k x → refl)
  ; _∘ᴹ_ = λ {δ = δ} σᴹ δᴹ → sub (λ Ψ γ x → to σᴹ Ψ (δ ∘ γ) (to δᴹ Ψ γ x)) (λ {Ψ} {Φ} {γ} k x → trans (cong (to σᴹ Φ _) (to-pull δᴹ k x)) (to-pull σᴹ k (to δᴹ Ψ γ x)))
  ; _[_]Tᴹ = λ _ _ → one
  ; _[_]ᴹ_ = λ _ _ _ → one
  ; _[_]Iᴹ = λ {σ = σ} rᴹ σᴹ → int (λ Ψ γ x → about rᴹ Ψ (σ ∘ γ) (to σᴹ Ψ γ x)) (λ Ψ γ x → shape rᴹ Ψ (σ ∘ γ) (to σᴹ Ψ γ x))
      (λ {Ψ} {Φ} {γ} k x → trans (cong (about rᴹ Φ _) (to-pull σᴹ k x)) (about-pull rᴹ k (to σᴹ Ψ γ x)))
  ; assᴹ = refl ; idlᴹ = refl ; idrᴹ = refl ; [id]Tᴹ = refl ; [∘]Tᴹ = refl ; [id]Iᴹ = refl ; [∘]Iᴹ = refl
  ; [id]tᴹ = λ _ → refl
  ; [∘]tᴹ = λ _ _ _ → refl
  }
open Substitutions substitutions
open Model.Contexts sorts substitutions

record WithPlace (Γᴹ : Conᵈ Γ) (Ψ : Cube) (γ : Sub (cube Ψ) (Γ ▷I)) : Set where
  constructor place
  field
    before : on Γᴹ Ψ (pI ∘ γ)
    last : Value Ψ
    last-shape : Shape Ψ (qI [ γ ]I) last
open WithPlace

same-with : {Γᴹ : Conᵈ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) (Γ ▷I)} {x x' : on Γᴹ Ψ (pI ∘ γ)} {v v' : Value Ψ} {k : Shape Ψ (qI [ γ ]I) v} {k' : Shape Ψ (qI [ γ ]I) v'} →
  x ≡ x' → v ≡ v' → _≡_ {A = WithPlace Γᴹ Ψ γ} (place x v k) (place x' v' k')
same-with refl refl = refl

_with-place : Conᵈ Γ → Conᵈ (Γ ▷I)
Γᴹ with-place = con (WithPlace Γᴹ) (λ {e = e} k x → place (pull Γᴹ k (before x)) (λ y → last x (e y)) (shape-replaced (last-shape x) k))
  (λ k x → same-with {Γᴹ = Γᴹ} (pull-id Γᴹ k (before x)) refl) (λ k l m x → same-with {Γᴹ = Γᴹ} (pull-∘ Γᴹ k l m (before x)) refl)

onto-empty : {Γᴹ : Conᵈ Γ} {σ : Sub Γ ◇} {σᴹ : Subᵈ Γᴹ nothing-known σ} → σ ≡ ε →
  _≡ω_ {A = Σω (Sub Γ ◇) (Subᵈ Γᴹ nothing-known)} (σ , σᴹ) (ε , sub (λ _ _ _ → single) (λ _ _ → refl))
onto-empty refl = refl

contexts : Contexts
contexts = record
  { ◇ᴹ = nothing-known ; εᴹ = sub (λ _ _ _ → single) (λ _ _ → refl) ; ε∘ᴹ = refl ; ◇ηᴹ = onto-empty ◇η
  ; _▷ᴹ_ = λ Γᴹ _ → con (λ Ψ γ → on Γᴹ Ψ (p ∘ γ)) (pull Γᴹ) (pull-id Γᴹ) (pull-∘ Γᴹ)
  ; pᴹ = sub (λ _ _ x → x) (λ _ _ → refl) ; qᴹ = λ _ → one ; _,ᴹ_[_] = λ σᴹ _ _ → sub (to σᴹ) (to-pull σᴹ)
  ; ,∘ᴹ = λ _ _ → refl ; p∘ᴹ = λ _ → refl ; q[]ᴹ = λ _ _ _ _ → refl ; pqᴹ = λ _ _ → refl ; pq∘ᴹ = λ _ _ _ → refl
  ; _▷Iᴹ = _with-place
  ; pIᴹ = sub (λ _ _ → before) (λ _ _ → refl) ; qIᴹ = int (λ _ _ → last) (λ _ _ → last-shape) (λ _ _ → refl)
  ; _,Iᴹ_ = λ {Γᴹ = Γᴹ} σᴹ rᴹ → sub (λ Ψ γ x → place (to σᴹ Ψ γ x) (about rᴹ Ψ γ x) (shape rᴹ Ψ γ x)) (λ k x → same-with {Γᴹ = Γᴹ} (to-pull σᴹ k x) (about-pull rᴹ k x))
  ; startᴹ = int (λ _ _ _ _ → at-start) (λ _ _ _ → start-shape) (λ _ _ → refl) ; finishᴹ = int (λ _ _ _ _ → at-finish) (λ _ _ _ → finish-shape) (λ _ _ → refl)
  ; ,I∘ᴹ = refl ; pI∘ᴹ = refl ; qI[]ᴹ = refl ; pqIᴹ = refl ; pqI∘ᴹ = refl ; start[]ᴹ = refl ; finish[]ᴹ = refl
  }
open Contexts contexts
open Model.Places sorts substitutions contexts

-- Two places are the same if they are equal and have the same values.
same-place : {Γᴹ : Conᵈ Γ} {r s : Int Γ} {rᴹ : Intᵈ Γᴹ r} {sᴹ : Intᵈ Γᴹ s} → r ≡ s → (∀ Ψ γ x y → about rᴹ Ψ γ x y ≡ about sᴹ Ψ γ x y) → rᴹ is-place sᴹ
same-place {Γ = Γ} {Γᴹ = Γᴹ} {r} {rᴹ = rᴹ} {sᴹ} refl f = build {k = shape rᴹ} {shape sᴹ} {about-pull rᴹ} {about-pull sᴹ} (pointwise λ Ψ → pointwise λ γ → pointwise λ x → pointwise λ y → f Ψ γ x y)
  where
  build : {a b : ∀ Ψ γ → on Γᴹ Ψ γ → Value Ψ} {k : ∀ Ψ γ x → Shape Ψ (r [ γ ]I) (a Ψ γ x)} {l : ∀ Ψ γ x → Shape Ψ (r [ γ ]I) (b Ψ γ x)}
    {m : ∀ {Ψ Φ γ} {ρ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} (k : Known Φ Ψ ρ e) (x : on Γᴹ Ψ γ) → a Φ (γ ∘ ρ) (pull Γᴹ k x) ≡ λ y → a Ψ γ x (e y)}
    {n : ∀ {Ψ Φ γ} {ρ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} (k : Known Φ Ψ ρ e) (x : on Γᴹ Ψ γ) → b Φ (γ ∘ ρ) (pull Γᴹ k x) ≡ λ y → b Ψ γ x (e y)} →
    a ≡ b → _≡ω_ {A = Σω (Int Γ) (Intᵈ Γᴹ)} (r , int a k m) (r , int b l n)
  build refl = refl

or-no : ∀ a → a or no ≡ a
or-no yes = refl
or-no no = refl
or-yes : ∀ a → a or yes ≡ yes
or-yes yes = refl
or-yes no = refl
and-no : ∀ a → a and no ≡ no
and-no yes = refl
and-no no = refl
and-yes : ∀ a → a and yes ≡ a
and-yes yes = refl
and-yes no = refl
or-swap : ∀ a b → a or b ≡ b or a
or-swap yes b = sym (or-yes b)
or-swap no b = sym (or-no b)
and-swap : ∀ a b → a and b ≡ b and a
and-swap yes b = sym (and-yes b)
and-swap no b = sym (and-no b)
or-regroup : ∀ a b c → (a or b) or c ≡ a or (b or c)
or-regroup yes b c = refl
or-regroup no b c = refl
and-regroup : ∀ a b c → (a and b) and c ≡ a and (b and c)
and-regroup yes b c = refl
and-regroup no b c = refl
or-absorbs : ∀ a b → a or (a and b) ≡ a
or-absorbs yes b = refl
or-absorbs no b = refl
and-absorbs : ∀ a b → a and (a or b) ≡ a
and-absorbs yes b = refl
and-absorbs no b = refl
and-over-or : ∀ a b c → a and (b or c) ≡ (a and b) or (a and c)
and-over-or yes b c = refl
and-over-or no b c = refl
or-over-and : ∀ a b c → a or (b and c) ≡ (a or b) and (a or c)
or-over-and yes b c = refl
or-over-and no b c = refl

same-four : {a b c d : Bool} → a ≡ c → b ≡ d → four a b ≡ four c d
same-four refl refl = refl

places : Places
places = record
  { oppositeᴹ = λ rᴹ → int (λ Ψ γ x y → swap (about rᴹ Ψ γ x y)) (λ Ψ γ x → opposite-shape (shape rᴹ Ψ γ x)) (λ k x → cong (λ v y → swap (v y)) (about-pull rᴹ k x))
  ; _∪ᴹ_ = λ rᴹ sᴹ → int (λ Ψ γ x y → join (about rᴹ Ψ γ x y) (about sᴹ Ψ γ x y)) (λ Ψ γ x → union-shape (shape rᴹ Ψ γ x) (shape sᴹ Ψ γ x)) (λ {Ψ} {Φ} k x → both-same {Φ} join (about-pull rᴹ k x) (about-pull sᴹ k x))
  ; _∩ᴹ_ = λ rᴹ sᴹ → int (λ Ψ γ x y → meet (about rᴹ Ψ γ x y) (about sᴹ Ψ γ x y)) (λ Ψ γ x → meet-shape (shape rᴹ Ψ γ x) (shape sᴹ Ψ γ x)) (λ {Ψ} {Φ} k x → both-same {Φ} meet (about-pull rᴹ k x) (about-pull sᴹ k x))
  ; opposite[]ᴹ = refl ; ∪[]ᴹ = refl ; ∩[]ᴹ = refl ; opposite-startᴹ = refl ; opposite-finishᴹ = refl
  ; opposite-oppositeᴹ = refl ; opposite-∪ᴹ = refl ; opposite-∩ᴹ = refl
  ; start-∪ᴹ = refl
  ; ∪-startᴹ = same-place refl (λ _ _ _ _ → same-four (or-no _) (and-yes _))
  ; finish-∪ᴹ = refl
  ; ∪-finishᴹ = same-place refl (λ _ _ _ _ → same-four (or-yes _) (and-no _))
  ; start-∩ᴹ = refl
  ; ∩-startᴹ = same-place refl (λ _ _ _ _ → same-four (and-no _) (or-yes _))
  ; finish-∩ᴹ = refl
  ; ∩-finishᴹ = same-place refl (λ _ _ _ _ → same-four (and-yes _) (or-no _))
  ; ∪-swapᴹ = λ {r = r} {s = s} rᴹ sᴹ → same-place (∪-swap r s) (λ Ψ γ x y → same-four (or-swap (pos (about rᴹ Ψ γ x y)) _) (and-swap (neg (about rᴹ Ψ γ x y)) _))
  ; ∪-regroupᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → same-place (∪-regroup r s t) (λ Ψ γ x y → same-four (or-regroup (pos (about rᴹ Ψ γ x y)) _ _) (and-regroup (neg (about rᴹ Ψ γ x y)) _ _))
  ; ∪-absorbsᴹ = λ {r = r} {s = s} rᴹ sᴹ → same-place (∪-absorbs r s) (λ Ψ γ x y → same-four (or-absorbs (pos (about rᴹ Ψ γ x y)) _) (and-absorbs (neg (about rᴹ Ψ γ x y)) _))
  ; ∩-over-∪ᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → same-place (∩-over-∪ r s t) (λ Ψ γ x y → same-four (and-over-or (pos (about rᴹ Ψ γ x y)) _ _) (or-over-and (neg (about rᴹ Ψ γ x y)) _ _))
  }
  where
  both-same : ∀ {Φ} (f : Four → Four → Four) {v v' w w' : Value Φ} → v ≡ v' → w ≡ w' → _≡_ {A = Value Φ} (λ y → f (v y) (w y)) (λ y → f (v' y) (w' y))
  both-same f refl refl = refl
open Places places
open Model.Faces sorts substitutions contexts places

record OnFace (Γᴹ : Conᵈ Γ) {r : Int Γ} (rᴹ : Intᵈ Γᴹ r) (Ψ : Cube) (γ : Sub (cube Ψ) (Γ ▷F r)) : Set where
  constructor face
  field
    inside : on Γᴹ Ψ (pF ∘ γ)
    reached : pos (about rᴹ Ψ (pF ∘ γ) inside (bottom Ψ)) ≡ yes
open OnFace

still-reached : {Γᴹ : Conᵈ Γ} {r : Int Γ} (rᴹ : Intᵈ Γᴹ r) {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x : on Γᴹ Ψ γ) → pos (about rᴹ Ψ γ x (bottom Ψ)) ≡ yes → ∀ y → about rᴹ Ψ γ x y ≡ at-finish
still-reached rᴹ {Ψ} {γ} x e y = from (sure-finish (shape rᴹ Ψ γ x) e y)
  where
  from : ∀ {v} → Sure v → v ≡ at-finish
  from (sure a b) = same-four a b

finish-at : {Γᴹ : Conᵈ Γ} {r : Int Γ} {rᴹ : Intᵈ Γᴹ r} → rᴹ is-place finishᴹ → ∀ Ψ γ x y → pos (about rᴹ Ψ γ x y) ≡ yes
finish-at refl Ψ γ x y = refl

one-term : {A : Ty Γ i} {t u : Tm Γ A} → t ≡ u → _≡ω_ {A = Σω (Tm Γ A) (λ _ → One)} (t , one) (u , one)
one-term refl = refl

one-type : {A B : Ty Γ i} → A ≡ B → _≡ω_ {A = Σω (Ty Γ i) (λ _ → One)} (A , one) (B , one)
one-type refl = refl

same-face : {Γᴹ : Conᵈ Γ} {r : Int Γ} {rᴹ : Intᵈ Γᴹ r} {Ψ : Cube} {γ : Sub (cube Ψ) (Γ ▷F r)} {x x' : on Γᴹ Ψ (pF ∘ γ)} {e : _} {e' : _} → x ≡ x' → _≡_ {A = OnFace Γᴹ rᴹ Ψ γ} (face x e) (face x' e')
same-face refl = refl

on-face-known : (Γᴹ : Conᵈ Γ) {r : Int Γ} → Intᵈ Γᴹ r → Conᵈ (Γ ▷F r)
on-face-known Γᴹ rᴹ = con (OnFace Γᴹ rᴹ)
  (λ {Ψ} {Φ} {e = e} k x → face (pull Γᴹ k (inside x)) (trans (cong (λ v → pos (v (bottom Φ))) (about-pull rᴹ k (inside x))) (cong pos (still-reached rᴹ (inside x) (reached x) (e (bottom Φ))))))
  (λ k x → same-face {rᴹ = rᴹ} (pull-id Γᴹ k (inside x))) (λ k l m x → same-face {rᴹ = rᴹ} (pull-∘ Γᴹ k l m (inside x)))

faces : Faces
faces = record
  { _▷Fᴹ_ = λ Γᴹ rᴹ → on-face-known Γᴹ rᴹ
  ; pFᴹ = sub (λ _ _ → inside) (λ _ _ → refl)
  ; on-faceᴹ = λ {rᴹ = rᴹ} → same-place on-face (λ Ψ γ x y → still-reached rᴹ (inside x) (reached x) y)
  ; _,Fᴹ_ = λ {Γᴹ = Γᴹ} {rᴹ = rᴹ} σᴹ e → sub (λ Ψ γ x → face (to σᴹ Ψ γ x) (finish-at e Ψ γ x (bottom Ψ))) (λ k x → same-face {rᴹ = rᴹ} (to-pull σᴹ k x))
  ; ,F∘ᴹ = λ _ _ → refl ; pF∘ᴹ = λ _ → refl ; pqFᴹ = λ _ → refl ; pqF∘ᴹ = λ _ → refl
  ; splitᴹ = λ _ _ _ _ _ _ _ _ → one
  ; split[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl
  ; split-firstᴹ = λ {A = A} {r = r} {s} {t} {u} h _ _ _ _ _ a e f _ → one-term (split-first {A = A} {r = r} {s} {fstω h} {t} {u} {fstω a} {fstω e} (fstω f))
  ; split-secondᴹ = λ {A = A} {r = r} {s} {t} {u} h _ _ _ _ _ a e f _ → one-term (split-second {A = A} {r = r} {s} {fstω h} {t} {u} {fstω a} {fstω e} (fstω f))
  ; split-sameᴹ = λ {r = r} {s} {t} h _ _ _ _ _ → one-term (split-same {r = r} {s} (fstω h) t)
  ; absurdᴹ = λ _ _ → one
  ; absurd-anyᴹ = λ {t = t} e _ → one-term (absurd-any (fstω e) t)
  }
open Faces faces

-- An element with a new place that runs along the newest place of the cube
onward : {Γᴹ : Conᵈ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} → on Γᴹ Ψ γ → WithPlace Γᴹ (Ψ +) (γ ↑I)
onward {Γᴹ = Γᴹ} {Ψ} x = place (pull Γᴹ (known-older (known-id Ψ)) x) latest newest-shape

onward-pull : {Γᴹ : Conᵈ Γ} {Ψ Φ : Cube} {γ : Sub (cube Ψ) Γ} {ρ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} (k : Known Φ Ψ ρ e) (x : on Γᴹ Ψ γ) →
  onward {Γᴹ = Γᴹ} (pull Γᴹ k x) ≡ pull (Γᴹ with-place) (known-along k) (onward {Γᴹ = Γᴹ} x)
onward-pull {Γᴹ = Γᴹ} {Ψ} {Φ} k x = same-with {Γᴹ = Γᴹ}
  (trans (pull-∘ Γᴹ k (known-older (known-id Φ)) (known-older k) x) (sym (pull-∘ Γᴹ (known-older (known-id Ψ)) (known-along k) (known-older k) x))) refl

onward-to : {Δᴹ : Conᵈ Δ} {Γᴹ : Conᵈ Γ} {σ : Sub Δ Γ} (σᴹ : Subᵈ Δᴹ Γᴹ σ) {Ψ : Cube} {γ : Sub (cube Ψ) Δ} (x : on Δᴹ Ψ γ) →
  onward {Γᴹ = Γᴹ} (to σᴹ Ψ γ x) ≡ place (to σᴹ (Ψ +) (γ ∘ pI) (before (onward {Γᴹ = Δᴹ} x))) latest newest-shape
onward-to {Γᴹ = Γᴹ} σᴹ {Ψ} x = same-with {Γᴹ = Γᴹ} (sym (to-pull σᴹ (known-older (known-id Ψ)) x)) refl

-- An element whose new place has the value v is an element that runs along the new place, moved to v.
from-onward : {Γᴹ : Conᵈ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) (Γ ▷I)} (x : WithPlace Γᴹ Ψ γ) →
  x ≡ pull (Γᴹ with-place) {γ = (pI ∘ γ) ↑I} {ρ = id ,I (qI [ γ ]I)} (one-more (known-id Ψ) (last-shape x)) (onward {Γᴹ = Γᴹ} (before x))
from-onward {Γᴹ = Γᴹ} {Ψ} x = same-with {Γᴹ = Γᴹ} (sym (trans (pull-∘ Γᴹ (known-older (known-id Ψ)) (one-more (known-id Ψ) (last-shape x)) (known-id Ψ) (before x)) (pull-id Γᴹ (known-id Ψ) (before x)))) refl

-- A place that is at the finish on the whole line is at the finish at each of its points.
whole-line : {Γᴹ : Conᵈ Γ} {r : Int (Γ ▷I)} (rᴹ : Intᵈ (Γᴹ with-place) r) {Ψ : Cube} (γ : Sub (cube Ψ) Γ) (x : on Γᴹ Ψ γ) → pos (about rᴹ (Ψ +) (γ ↑I) (onward {Γᴹ = Γᴹ} x) (bottom (Ψ +))) ≡ yes →
  (k : Int (cube Ψ)) (v : Value Ψ) (l : Shape Ψ k v) → ∀ y → about rᴹ Ψ (γ ,I k) (place x v l) y ≡ at-finish
whole-line {Γᴹ = Γᴹ} rᴹ {Ψ} γ x e k v l y = trans (cong (λ z → about rᴹ Ψ (γ ,I k) z y) (from-onward {Γᴹ = Γᴹ} {γ = γ ,I k} (place x v l)))
  (trans (cong (λ w → w y) (about-pull rᴹ {γ = γ ↑I} {ρ = id ,I k} (one-more (known-id Ψ) l) (onward {Γᴹ = Γᴹ} x))) (still-reached rᴹ {γ = γ ↑I} (onward {Γᴹ = Γᴹ} x) e (y & v y)))

always-of : {Γᴹ : Conᵈ Γ} {r : Int (Γ ▷I)} → Intᵈ (Γᴹ with-place) r → Intᵈ Γᴹ (always r)
always-of rᴹ = int (λ Ψ γ x → throughout {Ψ} (about rᴹ (Ψ +) (γ ↑I) (onward x))) (λ Ψ γ x → always-shape (shape rᴹ (Ψ +) (γ ↑I) (onward x))) 
  (λ {Ψ} {Φ} {γ} {ρ} k x → trans (cong (λ z → throughout {Φ} (about rᴹ (Φ +) ((γ ∘ ρ) ↑I) z)) (onward-pull k x)) (cong (throughout {Φ}) (about-pull rᴹ (known-along k) (onward x))))

always-places : Model.Always.Always sorts substitutions contexts places faces
always-places = record
  { alwaysᴹ = always-of
  ; always[]ᴹ = λ {rᴹ = rᴹ} {σᴹ} → same-place refl λ Ψ γ x y → cong (λ z → throughout {Ψ} (about rᴹ (Ψ +) _ z) y) (onward-to σᴹ x)
  ; always-startᴹ = refl
  ; always-finishᴹ = refl
  ; always-sameᴹ = λ rᴹ → same-place refl λ Ψ γ x y → cong (λ v → four (pos (v (y & neither))) (neg (v (y & either-way)))) (about-pull rᴹ (known-older (known-id Ψ)) x)
  ; always-opposite-sameᴹ = λ rᴹ → same-place refl λ Ψ γ x y → cong (λ v → four (neg (v (y & neither))) (pos (v (y & either-way)))) (about-pull rᴹ (known-older (known-id Ψ)) x)
  ; always-∪ᴹ = refl
  ; always-∩ᴹ = refl
  ; always-lineᴹ = refl
  ; always-opposite-lineᴹ = refl
  ; everywhereᴹ = λ {r = r} rᴹ → same-place (everywhere r) λ Ψ γ x y → whole-line rᴹ (pF ∘ pI ∘ γ) (inside {rᴹ = always-of rᴹ} (before x)) (reached {rᴹ = always-of rᴹ} (before x)) (qI [ γ ]I) (last x) (last-shape x) y
  }

nothing-else : Model
nothing-else = record
  { sorts = sorts ; substitutions = substitutions ; contexts = contexts ; places = places ; faces = faces ; throughout = always-places
  ; functions = record
    { Πᴹ = λ _ _ → one ; lamᴹ = λ _ _ → one ; appᴹ = λ _ _ _ _ _ → one ; Π[]ᴹ = λ _ → refl ; lam[]ᴹ = λ _ _ _ _ → refl
    ; app[]ᴹ = λ _ _ _ _ _ _ _ _ → refl ; Πβᴹ = λ _ _ _ _ → refl ; Πηᴹ = λ _ _ _ _ → one-term Πη }
  ; pairs = record
    { Σᴹ = λ _ _ → one ; pairᴹ = λ _ _ _ _ → one ; part₁ᴹ = λ _ _ _ → one ; part₂ᴹ = λ _ _ _ _ → one ; Σ[]ᴹ = λ _ → refl ; pair[]ᴹ = λ _ _ _ _ _ _ _ → refl
    ; part₁[]ᴹ = λ _ _ _ _ _ _ → refl ; part₂[]ᴹ = λ _ _ _ _ _ _ _ _ → refl ; part₁-pairᴹ = λ _ _ _ _ _ → refl ; part₂-pairᴹ = λ _ _ _ _ _ _ → refl
    ; pair-partsᴹ = λ {t = t} _ → one-term (pair-parts {t = t}) }
  ; sums = record
    { Sumᴹ = λ _ _ → one ; inlᴹ = λ _ _ → one ; inrᴹ = λ _ _ → one ; Sum[]ᴹ = refl ; inl[]ᴹ = λ _ _ _ → refl ; inr[]ᴹ = λ _ _ _ → refl
    ; casesᴹ = λ _ _ _ _ _ _ _ _ → one ; cases[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl ; cases-inlᴹ = λ _ _ _ _ _ _ _ → refl ; cases-inrᴹ = λ _ _ _ _ _ _ _ → refl }
  ; small = record
    { Emptyᴹ = one ; Empty[]ᴹ = refl ; no-caseᴹ = λ _ _ _ _ → one ; no-case[]ᴹ = λ _ _ _ _ _ _ _ _ → refl
    ; Unitᴹ = one ; Unit[]ᴹ = refl ; unitᴹ = λ _ → one ; unit[]ᴹ = λ _ _ _ → refl ; one-caseᴹ = λ _ _ _ _ _ → one ; one-case[]ᴹ = λ _ _ _ _ _ _ _ _ _ → refl ; one-case-unitᴹ = λ _ _ _ _ → refl }
  ; paths = record
    { operations = record { Pathᴹ = λ _ _ _ → one ; alongᴹ = λ _ _ _ _ → one ; pointᴹ = λ _ _ _ _ → one }
    ; laws = record
      { Path[]ᴹ = λ _ _ → refl ; along[]ᴹ = λ _ _ _ _ _ _ _ _ _ → refl ; point[]ᴹ = λ _ _ _ _ _ _ _ → refl
      ; Pathβᴹ = λ _ _ _ _ _ → refl ; point-startᴹ = λ _ _ _ → refl ; point-finishᴹ = λ _ _ _ → refl }
    ; extensionality = record { Pathηᴹ = λ _ _ _ _ _ _ → one-term Pathη } }
  ; numbers = record
    { ℕᴹ = one ; zeᴹ = λ _ → one ; suᴹ = λ _ _ → one ; ℕ[]ᴹ = refl ; ze[]ᴹ = λ _ _ _ → refl ; su[]ᴹ = λ _ _ _ _ → refl
    ; recᴹ = λ _ _ _ _ _ _ _ _ _ → one ; reczeᴹ = λ _ _ _ _ _ _ _ → refl ; recsuᴹ = λ _ _ _ _ _ _ _ → refl
    ; rec[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl }
  ; transport = record
    { transpᴹ = λ _ _ _ _ _ → one ; transp[]ᴹ = λ _ _ _ _ _ _ → refl
    ; transp-reachedᴹ = λ {A = A} {r} {t} c d f e → one-term (transp-reached {A = A} {r} {fstω c} {t} {d = fstω d} (fstω f)) }
  ; compositions = record
    { compᴹ = λ _ _ _ _ _ _ _ → one ; comp[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl ; comp-zeᴹ = λ _ _ _ _ _ _ _ → refl
    ; comp-suᴹ = λ _ _ _ _ _ _ _ _ _ _ _ → refl
    ; comp-reachedᴹ = λ {A = A} {r = r} {s} {u} {a} c _ _ _ _ b e f _ _ → one-term (comp-reached {A = A} {r = r} {s} {fstω c} {u} {a} {fstω b} {e = fstω e} (fstω f)) }
  ; universes = record
    { Uᴹ = λ _ → one ; Elᴹ = λ _ → one ; codeᴹ = λ _ _ → one ; U[]ᴹ = refl ; El[]ᴹ = λ _ → refl ; code[]ᴹ = λ _ _ _ → refl
    ; Elcodeᴹ = λ _ → refl ; codeElᴹ = λ _ _ → refl ; Upᴹ = λ _ → one ; raiseᴹ = λ _ _ → one ; lowerᴹ = λ _ _ _ → one
    ; Up[]ᴹ = refl ; raise[]ᴹ = λ _ _ _ → refl ; lower[]ᴹ = λ _ _ _ _ _ → refl ; Upβᴹ = λ _ _ _ _ → refl ; Upηᴹ = λ _ _ _ _ → refl }
  ; marked = record
    { Markedᴹ = λ _ _ → one ; markᴹ = λ _ _ → one ; unmarkᴹ = λ _ _ _ → one
    ; Marked[]ᴹ = refl ; mark[]ᴹ = λ _ _ _ → refl ; unmark[]ᴹ = λ _ _ _ _ _ → refl ; Markedβᴹ = λ _ _ _ _ → refl ; Markedηᴹ = λ _ _ _ _ → refl }
  ; glued = record
    { Gluedᴹ = λ _ → one ; Glued[]ᴹ = λ _ → refl ; Glued-reachedᴹ = λ {g = g} gᴹ f → one-type (Glued-reached g (fstω f))
    ; unglueᴹ = λ _ _ _ _ → one ; unglue[]ᴹ = λ _ _ _ _ _ _ → refl ; glueᴹ = λ _ _ _ _ _ → one ; glue[]ᴹ = λ _ _ _ _ _ _ _ _ _ → refl
    ; unglue-glueᴹ = λ _ _ _ _ _ _ _ _ → refl ; glue-reachedᴹ = λ {g = g} gᴹ {t} {b} _ _ h f → one-term (glue-reached g t b (fstω h) (fstω f))
    ; unglue-reachedᴹ = λ {g = g} gᴹ {t} _ _ → one-term (unglue-reached g t) ; glue-unglueᴹ = λ {g = g} gᴹ {t} _ _ → one-term (glue-unglue g t)
    ; transp-Uᴹ = λ {r = r} {t} _ c _ _ d _ → one-term (transp-U r (fstω c) t (fstω d)) ; comp-Uᴹ = λ {A = A} {B} _ _ c _ _ _ _ b e _ b' _ _ → one-term (comp-U (fstω c) A B (fstω b) (fstω e)) }
  }

open Hold nothing-else using (every-con; every-int; equal-int)

-- The values of the places of a cube
given : ∀ Ψ {Φ} {γ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} → Known Φ Ψ γ e → on (every-con (cube Ψ)) Φ γ
given ∙ k = single
given (Ψ & A [ o ]) k = given Ψ (known-under-rest k)
given (Ψ +) {e = e} k = place (given Ψ (known-rest k)) (λ y → latest (e y)) (known-last k)

found : ∀ Ψ (r : Int (cube Ψ)) → Value Ψ
found Ψ r = about (every-int r) Ψ id (given Ψ (known-id Ψ))

found-shape : ∀ Ψ (r : Int (cube Ψ)) → Shape Ψ r (found Ψ r)
found-shape Ψ r = shape (every-int r) Ψ id (given Ψ (known-id Ψ))

without-value : ∀ {Ψ r v} → Shape Ψ r v → Shaped Ψ r
without-value start-shape = start-shaped
without-value finish-shape = finish-shaped
without-value newest-shape = newest-shaped
without-value opposite-newest = opposite-shaped
without-value (older-shape k) = older-shaped (without-value k)
without-value (under-shape k) = under-shaped (without-value k)
without-value (union-shape k l) = union-shaped (without-value k) (without-value l)
without-value (meet-shape k l) = meet-shaped (without-value k) (without-value l)

surely : ∀ Ψ → Int (cube Ψ) → Bool
surely Ψ r = pos (found Ψ r (bottom Ψ))

found-finish : ∀ Ψ {r : Int (cube Ψ)} → r ≡ finish → surely Ψ r ≡ yes
found-finish Ψ e = finish-at (equal-int e) Ψ id (given Ψ (known-id Ψ)) (bottom Ψ)

-- Whether a face of a cube is the whole cube can be decided.
decide : ∀ Ψ (r : Int (cube Ψ)) → Reached? r
decide Ψ r = pick (surely Ψ r) (is-finish (found-shape Ψ r)) (found-finish Ψ)
  where
  pick : ∀ a → (a ≡ yes → r ≡ finish) → (r ≡ finish → a ≡ yes) → Reached? r
  pick yes f g = is-reached (f refl)
  pick no f g = not-reached λ e → never (g e)
    where
    never : no ≡ yes → Cubes.Decisions.⊥ᵖ Variables
    never ()

-- If two faces cover a cube, one of them is the whole cube.
which : ∀ Ψ (r s : Int (cube Ψ)) → r ∪ s ≡ finish → Which r s
which Ψ r s h = pick (surely Ψ r) (surely Ψ s) (is-finish (found-shape Ψ r)) (is-finish (found-shape Ψ s)) (found-finish Ψ h)
  where
  pick : ∀ a b → (a ≡ yes → r ≡ finish) → (b ≡ yes → s ≡ finish) → a or b ≡ yes → Which r s
  pick yes b f g e = by-first (f refl)
  pick no yes f g e = by-second (g refl)

ends-apart : ∀ Ψ → start {cube Ψ} ≡ finish → Cubes.Decisions.⊥ᵖ Variables
ends-apart Ψ e = never (found-finish Ψ e)
  where
  never : no ≡ yes → Cubes.Decisions.⊥ᵖ Variables
  never ()

-- Terms on a face of a cube are equal if they are equal over every cube that reaches the face.
same-on-face : ∀ Ψ (r : Int (cube Ψ)) {A : Ty (cube Ψ ▷F r) i} (t u : Tm (cube Ψ ▷F r) A) →
  (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → t [ γ ,F f ] refl ≡ u [ γ ,F f ] refl) → t ≡ u
same-on-face Ψ r t u h = two-first (shape-covered (found-shape Ψ r) Ψ id (simple-id Ψ)) finish t u λ Φ γ _ f → cong (λ v → v [ pF ] refl) (h Φ γ f)

decisions : Decisions
decisions = record { decide = decide ; which = which ; shaped = λ Ψ r → without-value (found-shape Ψ r) ; ends-apart = ends-apart ; same-on-face = same-on-face }
