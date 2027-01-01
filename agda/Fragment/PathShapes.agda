open import Fragment.Contexts

module Fragment.PathShapes (Ω : Con) where

open import Equality
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Places
open import Fragment.Universes
open import Fragment.Model.Sorts
open import Fragment.Induction
import Fragment.Model.Substitutions
import Fragment.Model.Contexts
import Fragment.Model.Places
import Fragment.Model.Lifting
import Fragment.Model.Functions
import Fragment.Model.Pairs
import Fragment.Model.Paths
import Fragment.Model.Universes

open import Fragment.Shapes Ω
open import Fragment.SameValues Ω
open Sorts sorts
open Fragment.Model.Substitutions sorts using (_is_)
open Fragment.Model.Substitutions.Substitutions substitutions
open Fragment.Model.Contexts.Contexts contexts
open Fragment.Model.Places.Places places
open Fragment.Model.Lifting sorts substitutions contexts
open Fragment.Model.Functions sorts substitutions contexts
open Fragment.Model.Pairs sorts substitutions contexts
open Fragment.Model.Paths sorts substitutions contexts
open Fragment.Model.Universes sorts substitutions contexts
open Worlds
open Shape
open Change
open Shapes
open Value
open Ends
open Extended
open Placed

open Two

-- A term at a place on a line of types
Spot : {i : Nat} → (Int Ω → Ty Ω i) → Set
Spot T = Two (Int Ω) λ k → Tm Ω (T k)

module _ {i : Nat} {T : Int Ω → Ty Ω i} (V : ∀ k → End k → Tm Ω (T k) → Set (lev i)) where
  to-the-start : {s : Tm Ω (T start)} → V start (at-start refl) s → ∀ k (h : k ≡ start) {m : Tm Ω (T k)} → _≡_ {A = Spot T} (two start s) (two k m) → V k (at-start h) m
  to-the-start v k h e = carry₀ (λ y c → V (one-of y) (at-start (sym (cong one-of c))) (other-of y)) v e

  to-the-finish : {f : Tm Ω (T finish)} → V finish (at-finish refl) f → ∀ k (h : k ≡ finish) {m : Tm Ω (T k)} → _≡_ {A = Spot T} (two finish f) (two k m) → V k (at-finish h) m
  to-the-finish v k h e = carry₀ (λ y c → V (one-of y) (at-finish (sym (cong one-of c))) (other-of y)) v e

  -- A path stands for values at every place, and at the ends these are the values that the type names.
  record Course (m : ∀ k → Tm Ω (T k)) {s : Tm Ω (T start)} {f : Tm Ω (T finish)} (hs : ∀ k → k ≡ start → _≡_ {A = Spot T} (two start s) (two k (m k)))
    (hf : ∀ k → k ≡ finish → _≡_ {A = Spot T} (two finish f) (two k (m k))) (vs : V start (at-start refl) s) (vf : V finish (at-finish refl) f) : Set (lev i) where
    constructor course
    field
      along-it : ∀ k e → V k e (m k)
      starts : ∀ k h → along-it k (at-start h) ≡ to-the-start vs k h (hs k h)
      finishes : ∀ k h → along-it k (at-finish h) ≡ to-the-finish vf k h (hf k h)

  some-course : (m : ∀ k → Tm Ω (T k)) {s : Tm Ω (T start)} {f : Tm Ω (T finish)} (hs : ∀ k → k ≡ start → _≡_ {A = Spot T} (two start s) (two k (m k)))
    (hf : ∀ k → k ≡ finish → _≡_ {A = Spot T} (two finish f) (two k (m k))) (vs : V start (at-start refl) s) (vf : V finish (at-finish refl) f) → (∀ k → V k between (m k)) → Course m hs hf vs vf
  some-course m hs hf vs vf c = course (λ { k (at-start h) → to-the-start vs k h (hs k h) ; k (at-finish h) → to-the-finish vf k h (hf k h) ; k between → c k }) (λ k h → refl) (λ k h → refl)

  meets-start : (m : ∀ k → Tm Ω (T k)) {s : Tm Ω (T start)} (v : ∀ k e → V k e (m k)) {vs : V start (at-start refl) s} (q : m start ≡ s) →
    carry₀ (λ u _ → V start (at-start refl) u) (v start (at-start refl)) q ≡ vs → ∀ k h (e : _≡_ {A = Spot T} (two start s) (two k (m k))) → v k (at-start h) ≡ to-the-start vs k h e
  meets-start m v refl refl k refl e = refl

  meets-finish : (m : ∀ k → Tm Ω (T k)) {f : Tm Ω (T finish)} (v : ∀ k e → V k e (m k)) {vf : V finish (at-finish refl) f} (q : m finish ≡ f) →
    carry₀ (λ u _ → V finish (at-finish refl) u) (v finish (at-finish refl)) q ≡ vf → ∀ k h (e : _≡_ {A = Spot T} (two finish f) (two k (m k))) → v k (at-finish h) ≡ to-the-finish vf k h e
  meets-finish m v refl refl k refl e = refl
  same-courses : {m : ∀ k → Tm Ω (T k)} {s : Tm Ω (T start)} {f : Tm Ω (T finish)} {hs : ∀ k → k ≡ start → _≡_ {A = Spot T} (two start s) (two k (m k))}
    {hf : ∀ k → k ≡ finish → _≡_ {A = Spot T} (two finish f) (two k (m k))} {vs : V start (at-start refl) s} {vf : V finish (at-finish refl) f} (c d : Course m hs hf vs vf) →
    Course.along-it c ≡ Course.along-it d → c ≡ d
  same-courses {m} {hs = hs} {hf} {vs} {vf} (course u a b) (course v a' b') e = lemma u v e a b a' b'
    where
    lemma : ∀ u v → u ≡ v → ∀ a b a' b' → _≡_ {A = Course m hs hf vs vf} (course u a b) (course v a' b')
    lemma u v refl a b a' b' = refl
open Course

module _ {A : Ty (Ω ▷I) i} {s : Tm Ω (A [ ⟨ start ⟩I ]T)} {f : Tm Ω (A [ ⟨ finish ⟩I ]T)} where
  all-along : Tm Ω (Path A s f) → ∀ k → Tm Ω (A [ ⟨ k ⟩I ]T)
  all-along w k = point {A = A} {s} {f} w refl k refl

  from-start : (w : Tm Ω (Path A s f)) → ∀ k → k ≡ start → _≡_ {A = Spot λ k → A [ ⟨ k ⟩I ]T} (two start s) (two k (all-along w k))
  from-start w k refl = refl

  to-finish : (w : Tm Ω (Path A s f)) → ∀ k → k ≡ finish → _≡_ {A = Spot λ k → A [ ⟨ k ⟩I ]T} (two finish f) (two k (all-along w k))
  to-finish w k refl = refl

module _ {Γᴹ : Worlds Γ} {A : Ty (Γ ▷I) i} (Aᴹ : Shapes (Γᴹ ▷Iᴹ) i A) (γ : Sub Ω Γ) (x : World Γᴹ γ) where
  over-places : ∀ k → End k → Tm Ω (A [ γ ↑I ]T [ ⟨ k ⟩I ]T) → Set (lev i)
  over-places k e = Values (at Aᴹ (γ ,I k) (placed x e))

  Courses : {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {f : Tm Γ (A [ ⟨ finish ⟩I ]T)} → Value Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) s → Value Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) f →
    Tm Ω (Path A s f [ γ ]T) → Set (lev i)
  Courses sᴹ fᴹ w = Course over-places (all-along {A = A [ γ ↑I ]T} w) (from-start {A = A [ γ ↑I ]T} w) (to-finish {A = A [ γ ↑I ]T} w) (of sᴹ γ x) (of fᴹ γ x)

Pathᴹ : {Γᴹ : Worlds Γ} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {f : Tm Γ (A [ ⟨ finish ⟩I ]T)} (Aᴹ : Shapes (Γᴹ ▷Iᴹ) i A) →
  Value Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) s → Value Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) f → Shapes Γᴹ i (Path A s f)
Pathᴹ {A = A} {s} {f} Aᴹ sᴹ fᴹ = shapes λ γ x → shape (paths (A [ γ ↑I ]T) (s [ γ ] refl) (f [ γ ] refl)) (Courses Aᴹ γ x sᴹ fᴹ)
  (λ w → some-course (over-places Aᴹ γ x) (all-along {A = A [ γ ↑I ]T} w) (from-start {A = A [ γ ↑I ]T} w) (to-finish {A = A [ γ ↑I ]T} w) (of sᴹ γ x) (of fᴹ γ x)
    λ k → some (at Aᴹ (γ ,I k) (placed x between)) _)

along-written : {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {f : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C : Ty Γ i} (t : Tm (Γ ▷I) A) (a : t [ ⟨ start ⟩I ] refl ≡ s) (b : t [ ⟨ finish ⟩I ] refl ≡ f)
  (e : C ≡ Path A s f) (γ : Sub Ω Γ) → at-type (cong (_[ γ ]T) e) (along {A = A} t a b refl [ γ ] refl) ≡ along t a b e [ γ ] refl
along-written t a b refl γ = refl

at-world : {Γᴹ : Worlds Γ} {A : Ty Γ i} {Aᴹ : Shapes Γᴹ i A} {s t : Tm Γ A} {sᴹ : Value Γᴹ Aᴹ s} {tᴹ : Value Γᴹ Aᴹ t} (e : _≡ω_ {A = Σω (Tm Γ A) (Value Γᴹ Aᴹ)} (s , sᴹ) (t , tᴹ)) →
  ∀ γ x → carry₀ (λ u _ → Values (at Aᴹ γ x) u) (of sᴹ γ x) (cong (λ u → u [ γ ] refl) (fstω e)) ≡ of tᴹ γ x
at-world refl γ x = refl

alongᴹ : {Γᴹ : Worlds Γ} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {f : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C : Ty Γ i} {t : Tm (Γ ▷I) A} {Cᴹ : Shapes Γᴹ i C} {Aᴹ : Shapes (Γᴹ ▷Iᴹ) i A}
  {sᴹ : Value Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) s} {fᴹ : Value Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) f} (tᴹ : Value (Γᴹ ▷Iᴹ) Aᴹ t)
  (a : _≡ω_ {A = Σω (Tm Γ _) (Value Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (s , sᴹ))
  (b : _≡ω_ {A = Σω (Tm Γ _) (Value Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (f , fᴹ)) (e : Cᴹ is Pathᴹ Aᴹ sᴹ fᴹ) → Value Γᴹ Cᴹ (along t (fstω a) (fstω b) (fstω e))
alongᴹ {A = A} {t = t} {Aᴹ = Aᴹ} {sᴹ} {fᴹ} tᴹ a b e = value λ γ x →
  carried {Aᴹ = Pathᴹ Aᴹ sᴹ fᴹ} e γ x {along {A = A} t (fstω a) (fstω b) refl [ γ ] refl} (along-written {A = A} t (fstω a) (fstω b) (fstω e) γ)
    (course (λ k k-end → of tᴹ (γ ,I k) (placed x k-end))
      (λ k h → meets-start (over-places Aᴹ γ x) (λ k → t [ γ ,I k ] refl) (λ k k-end → of tᴹ (γ ,I k) (placed x k-end)) (cong (λ u → u [ γ ] refl) (fstω a)) (at-world {Aᴹ = Aᴹ [ oneI startᴹ ]Tᴹ} a γ x) k h _)
      (λ k h → meets-finish (over-places Aᴹ γ x) (λ k → t [ γ ,I k ] refl) (λ k k-end → of tᴹ (γ ,I k) (placed x k-end)) (cong (λ u → u [ γ ] refl) (fstω b)) (at-world {Aᴹ = Aᴹ [ oneI finishᴹ ]Tᴹ} b γ x) k h _))

point-written : {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {f : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C D : Ty Γ i} (t : Tm Γ C) (e : C ≡ Path A s f) (r : Int Γ) (d : D ≡ A [ ⟨ r ⟩I ]T) (γ : Sub Ω Γ) →
  at-type (cong (_[ γ ]T) d) (all-along {A = A [ γ ↑I ]T} {s [ γ ] refl} {f [ γ ] refl} (at-type (cong (_[ γ ]T) (sym e)) (t [ γ ] refl)) (r [ γ ]I)) ≡ point {A = A} t e r d [ γ ] refl
point-written t refl r refl γ = refl

pointᴹ : {Γᴹ : Worlds Γ} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {f : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C D : Ty Γ i} {t : Tm Γ C} {r : Int Γ} {Cᴹ : Shapes Γᴹ i C} {Dᴹ : Shapes Γᴹ i D}
  {Aᴹ : Shapes (Γᴹ ▷Iᴹ) i A} {sᴹ : Value Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) s} {fᴹ : Value Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) f} → Value Γᴹ Cᴹ t → (e : Cᴹ is Pathᴹ Aᴹ sᴹ fᴹ) (rᴹ : Ends Γᴹ r)
  (d : Dᴹ is Aᴹ [ oneI rᴹ ]Tᴹ) → Value Γᴹ Dᴹ (point t (fstω e) r (fstω d))
pointᴹ {A = A} {t = t} {r} {Aᴹ = Aᴹ} {sᴹ} {fᴹ} tᴹ e rᴹ d = value λ γ x → carried {Aᴹ = Aᴹ [ oneI rᴹ ]Tᴹ} d γ x (point-written {A = A} t (fstω e) r (fstω d) γ)
  (along-it (carried {Bᴹ = Pathᴹ Aᴹ sᴹ fᴹ} (symω e) γ x refl (of tᴹ γ x)) (r [ γ ]I) (end rᴹ γ x))

along-again : {Γᴹ : Worlds Γ} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {f : Tm Γ (A [ ⟨ finish ⟩I ]T)} (Aᴹ : Shapes (Γᴹ ▷Iᴹ) i A) (sᴹ : Value Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) s)
  (fᴹ : Value Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) f) {t : Tm Γ (Path A s f)} (tᴹ : Value Γᴹ (Pathᴹ Aᴹ sᴹ fᴹ) t) (uᴹ : Value Γᴹ (Pathᴹ Aᴹ sᴹ fᴹ) (along (point (t [ pI ] refl) refl qI refl) refl refl refl)) →
  (∀ γ x k e → along-it (of uᴹ γ x) k e ≡ along-it (of tᴹ γ x) k e) → _≡ω_ {A = Σω (Tm Γ (Path A s f)) (Value Γᴹ (Pathᴹ Aᴹ sᴹ fᴹ))} (_ , uᴹ) (t , tᴹ)
along-again {A = A} {s} {f} Aᴹ sᴹ fᴹ {t} tᴹ uᴹ h = again uᴹ tᴹ (Pathη {A = A} {s} {f} {t}) λ γ x →
  same-course γ x (cong (λ u → u [ γ ] refl) (Pathη {A = A} {s} {f} {t})) (of uᴹ γ x) (of tᴹ γ x) (h γ x)
  where
  equal-courses : ∀ γ x {w : Tm Ω (Path A s f [ γ ]T)} (c d : Courses Aᴹ γ x sᴹ fᴹ w) → (∀ k e → along-it c k e ≡ along-it d k e) → c ≡ d
  equal-courses γ x c d h = same-courses (over-places Aᴹ γ x) c d (pointwise λ k → pointwise (h k))
  carried-along : ∀ γ x {u w : Tm Ω (Path A s f [ γ ]T)} (e : u ≡ w) (c : Courses Aᴹ γ x sᴹ fᴹ u) → along-it (carry₀ (λ u _ → Courses Aᴹ γ x sᴹ fᴹ u) c e) ≡
    carry₀ (λ m _ → ∀ k k-end → over-places Aᴹ γ x k k-end (m k)) (along-it c) (cong (all-along {A = A [ γ ↑I ]T} {s [ γ ] refl} {f [ γ ] refl}) e)
  carried-along γ x refl c = refl
  same-course : ∀ γ x (e : (along {A = A} {s} {f} (point (t [ pI ] refl) refl qI refl) refl refl refl) [ γ ] refl ≡ t [ γ ] refl) (c : Courses Aᴹ γ x sᴹ fᴹ ((along {A = A} {s} {f} (point (t [ pI ] refl) refl qI refl) refl refl refl) [ γ ] refl)) (d : Courses Aᴹ γ x sᴹ fᴹ (t [ γ ] refl)) →
    (∀ k k-end → along-it c k k-end ≡ along-it d k k-end) → carry₀ (λ u _ → Courses Aᴹ γ x sᴹ fᴹ u) c e ≡ d
  same-course γ x e c d h = equal-courses γ x {t [ γ ] refl} (carry₀ (λ u _ → Courses Aᴹ γ x sᴹ fᴹ u) c e) d λ k k-end →
    trans (cong (λ (v : ∀ k k-end → over-places Aᴹ γ x k k-end (all-along {A = A [ γ ↑I ]T} {s [ γ ] refl} {f [ γ ] refl} (t [ γ ] refl) k)) → v k k-end)
      (carried-along γ x {(along {A = A} {s} {f} (point {A = A [ pI ↑I ]T} {s [ pI ] refl} {f [ pI ] refl} (t [ pI ] refl) refl qI refl) refl refl refl) [ γ ] refl} {t [ γ ] refl} e c)) (h k k-end)

paths-model : Paths
paths-model = record
  { operations = record
    { Pathᴹ = Pathᴹ ; alongᴹ = λ {Aᴹ = Aᴹ} {xᴹ} {yᴹ} tᴹ a b e → alongᴹ {Aᴹ = Aᴹ} {xᴹ} {yᴹ} tᴹ a b e ; pointᴹ = λ {Aᴹ = Aᴹ} {xᴹ} {yᴹ} tᴹ e rᴹ d → pointᴹ {Aᴹ = Aᴹ} {xᴹ} {yᴹ} tᴹ e rᴹ d }
  ; laws = record
    { Path[]ᴹ = λ a b → refl ; along[]ᴹ = (λ where f g a b a' b' refl refl e → refl) ; point[]ᴹ = (λ where f g refl refl refl e d → refl)
    ; Pathβᴹ = (λ where a b refl e refl → refl) ; point-startᴹ = (λ where {tᴹ = tᴹ} refl refl d → by-value λ γ x → starts (of tᴹ γ x) start refl) ; point-finishᴹ = (λ where {tᴹ = tᴹ} refl refl d → by-value λ γ x → finishes (of tᴹ γ x) finish refl) }
  ; extensionality = record { Pathηᴹ = λ {Aᴹ = Aᴹ} {xᴹ} {yᴹ} {tᴹ} f g e d a b → along-again Aᴹ xᴹ yᴹ tᴹ _ λ γ x k k-end → refl }
  }

