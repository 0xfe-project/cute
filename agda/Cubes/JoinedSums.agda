import Cubes.Decisions

module Cubes.JoinedSums (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Sums
open import Syntax.Kan
open import Syntax.SumOperations
open import Cubes.Base Variables
open import Cubes.Decisions Variables
open Decisions decisions
open import Cubes.Impossible Variables using (nothing-from; no-proof)
open import Cubes.Regions Variables using (Bool; true; false)
open import Cubes.Parts Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables using (_∥ᴷ_)
open import Cubes.Partial Variables
open import Cubes.PartialJoins Variables decisions
open import Cubes.Joining Variables decisions
open import Cubes.Heads Variables decisions
open import Cubes.Sums Variables using (Either; from-inl; from-inr; either)
open import Cubes.CarriedSums Variables decisions using (spread-shift)

false-not-true : false ≡ true → ⊥ᵖ
false-not-true ()

module SumHeads {Ψ i} {A B : Ty (cube Ψ) i} (L : Local Ψ i A) (K : Local Ψ i B) = Heads (partial (either L K)) is-known? (λ x e Φ' δ → is-known-stays x e Φ' δ) if-not-known

-- Whether the base of a composition is from the first type or from the second, all sides are from there if they are known.
all-sides-known : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {t g} → SidesOf (partial (either L K)) t g → Bool
all-sides-known {L = L} {K} O = SumHeads.all-heads L K {ρ = id} O

other-sides : {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u u' : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A}
  {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} {b' : a [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl} → u ≡ u' →
  comp {A = A} {r} {s} c u a b refl ≡ comp {A = A} {r} {s} c u' a b' refl
other-sides refl = refl

is-left? : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {t} → Partly (either L K) t → Bool
is-left? (known-value (from-inl _)) = true
is-left? (known-value (from-inr _)) = false
is-left? (unknown-value _ _ _ _ _) = false

is-left-stays : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {t} (x : Partly (either L K) t) → is-left? {L = L} {K} x ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ) → is-left? {L = L ∥ ρ} {K ∥ ρ} (partly-shift x Φ ρ) ≡ true
is-left-stays (known-value (from-inl _)) e Φ ρ = refl
is-left-stays (known-value (from-inr _)) e Φ ρ = no-proof (false-not-true e)
is-left-stays (unknown-value _ _ _ _ _) e Φ ρ = no-proof (false-not-true e)

left-along : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {X Y : Worth (partial (either L K))} → X ≡ Y → is-left? {L = L} {K} (its-value X) ≡ true → is-left? {L = L} {K} (its-value Y) ≡ true
left-along refl e = e

-- An element on a line that is known comes from the same type as the element at the start of the line.
line-left : ∀ {Ψ} {A B : Ty (cube (Ψ +)) i} {L : Local (Ψ +) i A} {K : Local (Ψ +) i B} {t} (x : Partly (either L K) t) {a} {g : Good (L ∥ ⟨ start ⟩I) a} → is-known? x ≡ true →
  _≡_ {A = Worth (partial (either L K) ∥ ⟨ start ⟩I)} (worth (t [ ⟨ start ⟩I ] refl) (partly-shift x Ψ ⟨ start ⟩I)) (worth (inl a refl) (known-value (from-inl g))) → is-left? {L = L} {K} x ≡ true
line-left (known-value (from-inl _)) e s = refl
line-left {L = L} {K} (known-value (from-inr _)) e s = no-proof (false-not-true (left-along {L = L ∥ ⟨ start ⟩I} {K ∥ ⟨ start ⟩I} (sym s) refl))
line-left (unknown-value _ _ _ _ _) e s = no-proof (false-not-true e)

-- The element of the first type that it comes from
left-of : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (d : Tm (cube Ψ) A) {t} (x : Partly (either L K) t) → is-left? {L = L} {K} x ≡ true → holds L Ψ id (left-or d t)
left-of {Ψ = Ψ} d (known-value (from-inl g)) e = val g Ψ id
left-of d (known-value (from-inr _)) e = nothing-from (false-not-true e)
left-of d (unknown-value _ _ _ _ _) e = nothing-from (false-not-true e)

left-of-shift : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (d : Tm (cube Ψ) A) {t} (x : Partly (either L K) t) e Φ (ρ : Φ ⇒ Ψ) →
  shift L Ψ id (left-or d t) (left-of {L = L} {K} d x e) Φ ρ ≡ left-of {L = L ∥ ρ} {K ∥ ρ} (d [ ρ ] refl) (partly-shift x Φ ρ) (is-left-stays {L = L} {K} x e Φ ρ)
left-of-shift {Ψ = Ψ} d (known-value (from-inl g)) e Φ ρ = val-shift g Ψ id Φ ρ
left-of-shift d (known-value (from-inr _)) e Φ ρ = no-proof (false-not-true e)
left-of-shift d (unknown-value _ _ _ _ _) e Φ ρ = no-proof (false-not-true e)

left-of-same : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {d : Tm (cube Ψ) A} {t} {x y : Partly (either L K) t} {e e'} → x ≡ y → left-of {L = L} {K} d x e ≡ left-of {L = L} {K} d y e'
left-of-same refl = refl

left-worth : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} → Worth L → Worth (partial (either L K))
left-worth {L = L} X = worth (inl (term X) refl) (known-value (from-inl (spread L (its-value X))))

was-left : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (d : Tm (cube Ψ) A) {t} (x : Partly (either L K) t) (e : is-left? {L = L} {K} x ≡ true) →
  _≡_ {A = Worth (partial (either L K))} (worth t x) (left-worth {L = L} {K} (worth (left-or d t) (left-of {L = L} {K} d x e)))
was-left {L = L} {K} d (known-value (from-inl g)) e = cong (λ h → worth _ (known-value (from-inl h))) (sym (spread-val g))
was-left d (known-value (from-inr _)) e = no-proof (false-not-true e)
was-left d (unknown-value _ _ _ _ _) e = no-proof (false-not-true e)

left-carried-along : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (d : Tm (cube Ψ) A) {a} (g : Good L a) {t} (e : inl a refl ≡ t) {y : Partly (either L K) t} {h} →
  carry₀ (λ v _ → Partly (either L K) v) (known-value (from-inl g)) e ≡ y → carry₀ (λ v _ → holds L Ψ id v) (val g Ψ id) (cong (left-or d) e) ≡ left-of {L = L} {K} d y h
left-carried-along d g refl refl = refl

-- Sides that start at an element of the first type
module FromLeft {Ψ i} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) {a : Tm (cube Ψ) A} (g : Good L a)
  (O : SidesOf (partial (either L K)) (inl a refl) (known-good (either L K) (spread (either L K) (from-inl g)))) (h : all-sides-known {L = L} {K} O ≡ true) where
  open Lines O
  private
    S = partial (either L K)

  left-side : ∀ Φ (ρ : Φ ⇒ Ψ +) f → is-left? {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (side (sides-at-face O) Φ ρ f) ≡ true
  left-side Φ ρ f = left-along {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (side-on-line Φ ρ f) (is-left-stays {L = L ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} {K ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} (its-value on-the-line)
      (line-left {L = L ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} {K ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} (its-value on-the-line) {g = g ∣ᵍ (pI ∘ ρ)} (SumHeads.each-head L K {ρ = id} O h (Φ +) _ _) (line-starts Φ (pI ∘ ρ) (reached-below ρ f))) Φ ⟨ qI [ ρ ]I ⟩I)
    where
    on-the-line = line-worth Φ (pI ∘ ρ) (reached-below ρ f)

  left-term : Tm (cube Ψ ▷I ▷F along-at O) (A [ pI ∘ pF ]T)
  left-term = left-or (a [ pI ∘ pF ] refl) (term-at O)

  left-sides : SidesOf L a g
  left-sides = sides-of {reached-at = reached-at O} {along-at O} (stays-at O) {left-term}
    (sides (λ Φ ρ f → left-of {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (a [ pI ∘ ρ ] refl) (side (sides-at-face O) Φ ρ f) (left-side Φ ρ f))
      (λ Φ ρ f Φ' δ → trans (left-of-shift {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (a [ pI ∘ ρ ] refl) (side (sides-at-face O) Φ ρ f) (left-side Φ ρ f) Φ' δ) (left-of-same {L = L ∥ (pI ∘ ρ ∘ δ)} {K ∥ (pI ∘ ρ ∘ δ)} (side-shift (sides-at-face O) Φ ρ f Φ' δ))))
    (cong (left-or (a [ pF ] refl)) (agrees-at O))
    (λ Φ ρ f → left-carried-along {L = L ∥ ρ} {K ∥ ρ} (a [ ρ ] refl) (g ∣ᵍ ρ) _ (meets-at O Φ ρ f))

  sides-left : term-at O ≡ inl left-term refl
  sides-left = same-on-face (Ψ +) (along-at O) (term-at O) (inl left-term refl) λ Φ ρ f →
    cong term (was-left {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (a [ pI ∘ ρ ] refl) (side (sides-at-face O) Φ ρ f) (left-side Φ ρ f))

  left-composed : composed (with-base O) ≡ inl (composed (with-base left-sides)) refl
  left-composed = trans (other-sides {A = Sum A B} {reached-at O} {along-at O} {stays-at O} {a = inl a refl} {agrees-at O} {cong (λ v → inl v refl) (cong (left-or (a [ pF ] refl)) (agrees-at O))} sides-left)
    (comp-inl A B {reached-at O} {along-at O} (stays-at O) left-term a _)

  left-joined : holds L Ψ id (composed (with-base left-sides))
  left-joined = join M Ψ id (with-base left-sides)

  left-join : Partly (either L K) (composed (with-base O))
  left-join = renamed S {id} (sym left-composed) (known-value (from-inl (spread L left-joined)))

  left-join-shift : ∀ Φ (ρ : Φ ⇒ Ψ) → partly-shift left-join Φ ρ ≡
    renamed (S ∥ ρ) {id} (cong (λ v → v [ ρ ] refl) (sym left-composed)) (known-value (from-inl (spread (L ∥ ρ) (join M Φ ρ (with-base left-sides ∣ᵒ ρ)))))
  left-join-shift Φ ρ = trans (renamed-shift S {id} (sym left-composed) (known-value (from-inl (spread L left-joined))) Φ ρ)
    (cong (λ x → renamed (S ∥ ρ) {id} (cong (λ v → v [ ρ ] refl) (sym left-composed)) (known-value (from-inl x)))
      (trans (spread-shift L left-joined Φ ρ) (cong (spread (L ∥ ρ)) (join-shift M Ψ id (with-base left-sides) Φ ρ))))

  left-join-reached : (f : reached-at O ≡ finish) → renamed S {id} (composition-reached (with-base O) f) left-join ≡ last-side (with-base O) f
  left-join-reached f = from-worth {L = S} (trans (sym (same-worth {L = S} (sym left-composed) refl))
      (trans (cong (left-worth {L = L} {K}) (same-worth {L = L} (composition-reached (with-base left-sides) f) (join-reached M Ψ id (with-base left-sides) f)))
        (sym (was-left {L = L} {K} a (last-side (with-base O) f) (left-side Ψ (id ,I finish) _))))) _

for-left : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) {a : Tm (cube Ψ) A} (g : Good L a) →
  For (partial (either L K)) (partial-completion (either L K)) Ψ id (inl a refl) (known-good (either L K) (spread (either L K) (from-inl g)))
for-left {L = L} {K} M N g = record
  { good-sides = λ Φ δ O → all-sides-known {L = L ∥ δ} {K ∥ δ} O
  ; good-stays = λ Φ δ O h Φ' ε → SumHeads.all-heads-stay (L ∥ δ) (K ∥ δ) {ρ = id} O h ε
  ; not-good = λ Φ δ O → SumHeads.some-head-missing (L ∥ δ) (K ∥ δ) {ρ = id} O
  ; join-good = λ Φ δ O h → FromLeft.left-join {L = L ∥ δ} {K ∥ δ} (M ∥ᴷ δ) (N ∥ᴷ δ) (g ∣ᵍ δ) O h
  ; join-good-shift = λ Φ δ O h Φ' ε → FromLeft.left-join-shift {L = L ∥ δ} {K ∥ δ} (M ∥ᴷ δ) (N ∥ᴷ δ) (g ∣ᵍ δ) O h Φ' ε
  ; join-good-reached = λ Φ δ O h f → FromLeft.left-join-reached {L = L ∥ δ} {K ∥ δ} (M ∥ᴷ δ) (N ∥ᴷ δ) (g ∣ᵍ δ) O h f
  }

is-right? : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {t} → Partly (either L K) t → Bool
is-right? (known-value (from-inr _)) = true
is-right? (known-value (from-inl _)) = false
is-right? (unknown-value _ _ _ _ _) = false

is-right-stays : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {t} (x : Partly (either L K) t) → is-right? {L = L} {K} x ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ) → is-right? {L = L ∥ ρ} {K ∥ ρ} (partly-shift x Φ ρ) ≡ true
is-right-stays (known-value (from-inr _)) e Φ ρ = refl
is-right-stays (known-value (from-inl _)) e Φ ρ = no-proof (false-not-true e)
is-right-stays (unknown-value _ _ _ _ _) e Φ ρ = no-proof (false-not-true e)

right-along : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {X Y : Worth (partial (either L K))} → X ≡ Y → is-right? {L = L} {K} (its-value X) ≡ true → is-right? {L = L} {K} (its-value Y) ≡ true
right-along refl e = e

-- An element on a line that is known comes from the same type as the element at the start of the line.
line-right : ∀ {Ψ} {A B : Ty (cube (Ψ +)) i} {L : Local (Ψ +) i A} {K : Local (Ψ +) i B} {t} (x : Partly (either L K) t) {a} {g : Good (K ∥ ⟨ start ⟩I) a} → is-known? x ≡ true →
  _≡_ {A = Worth (partial (either L K) ∥ ⟨ start ⟩I)} (worth (t [ ⟨ start ⟩I ] refl) (partly-shift x Ψ ⟨ start ⟩I)) (worth (inr a refl) (known-value (from-inr g))) → is-right? {L = L} {K} x ≡ true
line-right (known-value (from-inr _)) e s = refl
line-right {L = L} {K} (known-value (from-inl _)) e s = no-proof (false-not-true (right-along {L = L ∥ ⟨ start ⟩I} {K ∥ ⟨ start ⟩I} (sym s) refl))
line-right (unknown-value _ _ _ _ _) e s = no-proof (false-not-true e)

-- The element of the second type that it comes from
right-of : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (d : Tm (cube Ψ) B) {t} (x : Partly (either L K) t) → is-right? {L = L} {K} x ≡ true → holds K Ψ id (right-or d t)
right-of {Ψ = Ψ} d (known-value (from-inr g)) e = val g Ψ id
right-of d (known-value (from-inl _)) e = nothing-from (false-not-true e)
right-of d (unknown-value _ _ _ _ _) e = nothing-from (false-not-true e)

right-of-shift : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (d : Tm (cube Ψ) B) {t} (x : Partly (either L K) t) e Φ (ρ : Φ ⇒ Ψ) →
  shift K Ψ id (right-or d t) (right-of {L = L} {K} d x e) Φ ρ ≡ right-of {L = L ∥ ρ} {K ∥ ρ} (d [ ρ ] refl) (partly-shift x Φ ρ) (is-right-stays {L = L} {K} x e Φ ρ)
right-of-shift {Ψ = Ψ} d (known-value (from-inr g)) e Φ ρ = val-shift g Ψ id Φ ρ
right-of-shift d (known-value (from-inl _)) e Φ ρ = no-proof (false-not-true e)
right-of-shift d (unknown-value _ _ _ _ _) e Φ ρ = no-proof (false-not-true e)

right-of-same : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {d : Tm (cube Ψ) B} {t} {x y : Partly (either L K) t} {e e'} → x ≡ y → right-of {L = L} {K} d x e ≡ right-of {L = L} {K} d y e'
right-of-same refl = refl

right-worth : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} → Worth K → Worth (partial (either L K))
right-worth {K = K} X = worth (inr (term X) refl) (known-value (from-inr (spread K (its-value X))))

was-right : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (d : Tm (cube Ψ) B) {t} (x : Partly (either L K) t) (e : is-right? {L = L} {K} x ≡ true) →
  _≡_ {A = Worth (partial (either L K))} (worth t x) (right-worth {L = L} {K} (worth (right-or d t) (right-of {L = L} {K} d x e)))
was-right {L = L} {K} d (known-value (from-inr g)) e = cong (λ h → worth _ (known-value (from-inr h))) (sym (spread-val g))
was-right d (known-value (from-inl _)) e = no-proof (false-not-true e)
was-right d (unknown-value _ _ _ _ _) e = no-proof (false-not-true e)

right-carried-along : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (d : Tm (cube Ψ) B) {a} (g : Good K a) {t} (e : inr a refl ≡ t) {y : Partly (either L K) t} {h} →
  carry₀ (λ v _ → Partly (either L K) v) (known-value (from-inr g)) e ≡ y → carry₀ (λ v _ → holds K Ψ id v) (val g Ψ id) (cong (right-or d) e) ≡ right-of {L = L} {K} d y h
right-carried-along d g refl refl = refl

-- Sides that start at an element of the second type
module FromRight {Ψ i} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) {a : Tm (cube Ψ) B} (g : Good K a)
  (O : SidesOf (partial (either L K)) (inr a refl) (known-good (either L K) (spread (either L K) (from-inr g)))) (h : all-sides-known {L = L} {K} O ≡ true) where
  open Lines O
  private
    S = partial (either L K)

  right-side : ∀ Φ (ρ : Φ ⇒ Ψ +) f → is-right? {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (side (sides-at-face O) Φ ρ f) ≡ true
  right-side Φ ρ f = right-along {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (side-on-line Φ ρ f) (is-right-stays {L = L ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} {K ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} (its-value on-the-line)
      (line-right {L = L ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} {K ∥ (pI ∘ ρ ∘ pI {Γ = cube Φ})} (its-value on-the-line) {g = g ∣ᵍ (pI ∘ ρ)} (SumHeads.each-head L K {ρ = id} O h (Φ +) _ _) (line-starts Φ (pI ∘ ρ) (reached-below ρ f))) Φ ⟨ qI [ ρ ]I ⟩I)
    where
    on-the-line = line-worth Φ (pI ∘ ρ) (reached-below ρ f)

  right-term : Tm (cube Ψ ▷I ▷F along-at O) (B [ pI ∘ pF ]T)
  right-term = right-or (a [ pI ∘ pF ] refl) (term-at O)

  right-sides : SidesOf K a g
  right-sides = sides-of {reached-at = reached-at O} {along-at O} (stays-at O) {right-term}
    (sides (λ Φ ρ f → right-of {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (a [ pI ∘ ρ ] refl) (side (sides-at-face O) Φ ρ f) (right-side Φ ρ f))
      (λ Φ ρ f Φ' δ → trans (right-of-shift {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (a [ pI ∘ ρ ] refl) (side (sides-at-face O) Φ ρ f) (right-side Φ ρ f) Φ' δ) (right-of-same {L = L ∥ (pI ∘ ρ ∘ δ)} {K ∥ (pI ∘ ρ ∘ δ)} (side-shift (sides-at-face O) Φ ρ f Φ' δ))))
    (cong (right-or (a [ pF ] refl)) (agrees-at O))
    (λ Φ ρ f → right-carried-along {L = L ∥ ρ} {K ∥ ρ} (a [ ρ ] refl) (g ∣ᵍ ρ) _ (meets-at O Φ ρ f))

  sides-right : term-at O ≡ inr right-term refl
  sides-right = same-on-face (Ψ +) (along-at O) (term-at O) (inr right-term refl) λ Φ ρ f →
    cong term (was-right {L = L ∥ (pI ∘ ρ)} {K ∥ (pI ∘ ρ)} (a [ pI ∘ ρ ] refl) (side (sides-at-face O) Φ ρ f) (right-side Φ ρ f))

  right-composed : composed (with-base O) ≡ inr (composed (with-base right-sides)) refl
  right-composed = trans (other-sides {A = Sum A B} {reached-at O} {along-at O} {stays-at O} {a = inr a refl} {agrees-at O} {cong (λ v → inr v refl) (cong (right-or (a [ pF ] refl)) (agrees-at O))} sides-right)
    (comp-inr A B {reached-at O} {along-at O} (stays-at O) right-term a _)

  right-joined : holds K Ψ id (composed (with-base right-sides))
  right-joined = join N Ψ id (with-base right-sides)

  right-join : Partly (either L K) (composed (with-base O))
  right-join = renamed S {id} (sym right-composed) (known-value (from-inr (spread K right-joined)))

  right-join-shift : ∀ Φ (ρ : Φ ⇒ Ψ) → partly-shift right-join Φ ρ ≡
    renamed (S ∥ ρ) {id} (cong (λ v → v [ ρ ] refl) (sym right-composed)) (known-value (from-inr (spread (K ∥ ρ) (join N Φ ρ (with-base right-sides ∣ᵒ ρ)))))
  right-join-shift Φ ρ = trans (renamed-shift S {id} (sym right-composed) (known-value (from-inr (spread K right-joined))) Φ ρ)
    (cong (λ x → renamed (S ∥ ρ) {id} (cong (λ v → v [ ρ ] refl) (sym right-composed)) (known-value (from-inr x)))
      (trans (spread-shift K right-joined Φ ρ) (cong (spread (K ∥ ρ)) (join-shift N Ψ id (with-base right-sides) Φ ρ))))

  right-join-reached : (f : reached-at O ≡ finish) → renamed S {id} (composition-reached (with-base O) f) right-join ≡ last-side (with-base O) f
  right-join-reached f = from-worth {L = S} (trans (sym (same-worth {L = S} (sym right-composed) refl))
      (trans (cong (right-worth {L = L} {K}) (same-worth {L = K} (composition-reached (with-base right-sides) f) (join-reached N Ψ id (with-base right-sides) f)))
        (sym (was-right {L = L} {K} a (last-side (with-base O) f) (right-side Ψ (id ,I finish) _))))) _

for-right : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) {a : Tm (cube Ψ) B} (g : Good K a) →
  For (partial (either L K)) (partial-completion (either L K)) Ψ id (inr a refl) (known-good (either L K) (spread (either L K) (from-inr g)))
for-right {L = L} {K} M N g = record
  { good-sides = λ Φ δ O → all-sides-known {L = L ∥ δ} {K ∥ δ} O
  ; good-stays = λ Φ δ O h Φ' ε → SumHeads.all-heads-stay (L ∥ δ) (K ∥ δ) {ρ = id} O h ε
  ; not-good = λ Φ δ O → SumHeads.some-head-missing (L ∥ δ) (K ∥ δ) {ρ = id} O
  ; join-good = λ Φ δ O h → FromRight.right-join {L = L ∥ δ} {K ∥ δ} (M ∥ᴷ δ) (N ∥ᴷ δ) (g ∣ᵍ δ) O h
  ; join-good-shift = λ Φ δ O h Φ' ε → FromRight.right-join-shift {L = L ∥ δ} {K ∥ δ} (M ∥ᴷ δ) (N ∥ᴷ δ) (g ∣ᵍ δ) O h Φ' ε
  ; join-good-reached = λ Φ δ O h f → FromRight.right-join-reached {L = L ∥ δ} {K ∥ δ} (M ∥ᴷ δ) (N ∥ᴷ δ) (g ∣ᵍ δ) O h f
  }

known-joined : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) {t} (x : Either L K t) → Joined (partial (either L K)) Ψ id t (known-good (either L K) (spread (either L K) x))
known-joined {L = L} {K} M N (from-inl g) = joined-for (partial (either L K)) (partial-completion (either L K)) (for-left M N g)
known-joined {L = L} {K} M N (from-inr g) = joined-for (partial (either L K)) (partial-completion (either L K)) (for-right M N g)

module _ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) where
  sums-joined : FromValue (either L K)
  sums-joined Φ ρ = known-joined (M ∥ᴷ ρ) (N ∥ᴷ ρ)

  sums-joined-shift : FromValueShift (either L K) sums-joined
  sums-joined-shift Φ ρ (from-inl g) Φ' δ = joined-equal (partial (either L K) ∥ (ρ ∘ δ)) _ _ λ _ _ _ → refl
  sums-joined-shift Φ ρ (from-inr g) Φ' δ = joined-equal (partial (either L K) ∥ (ρ ∘ δ)) _ _ λ _ _ _ → refl
