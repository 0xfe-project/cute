import Cubes.Decisions

module Cubes.PartialCarry (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Decisions Variables
open Decisions decisions
open import Cubes.Regions Variables
open import Cubes.Parts Variables
open import Cubes.Kan Variables
open import Cubes.KanReached Variables
open import Cubes.Partial Variables
open import Cubes.Joining Variables decisions

-- A line of types over a cube, with what is said about the elements at its ends
record Line (Ψ : Cube) (i : Nat) : Set (lsuc (lev i)) where
  constructor line
  field
    types : Ty (cube Ψ ▷I) i
    stays-where : Int (cube Ψ)
    unchanging : Unchanging types stays-where
    at-start : Local Ψ i (types [ ⟨ start ⟩I ]T)
    at-finish : Local Ψ i (types [ ⟨ finish ⟩I ]T)
    same-ends : ∀ Φ (ρ : Φ ⇒ Ψ) → stays-where [ ρ ]I ≡ finish → about (types [ ρ ,I start ]T) (partial (at-start ∥ ρ)) ≡ about (types [ ρ ,I finish ]T) (partial (at-finish ∥ ρ))
open Line public

infixl 40 _∣ˡ_
_∣ˡ_ : ∀ {Ψ Φ} → Line Ψ i → Φ ⇒ Ψ → Line Φ i
W ∣ˡ ρ = line (types W [ ρ ↑I ]T) (stays-where W [ ρ ]I) (unchanging-at {A = types W} (unchanging W) ρ) (at-start W ∥ ρ) (at-finish W ∥ ρ) (λ Φ' δ f → same-ends W Φ' (ρ ∘ δ) f)

carried : ∀ {Ψ} (W : Line Ψ i) → Tm (cube Ψ) (types W [ ⟨ start ⟩I ]T) → Tm (cube Ψ) (types W [ ⟨ finish ⟩I ]T)
carried W t = transp (types W) (stays-where W) (unchanging W) t refl

Start : ∀ {Ψ} → Line Ψ i → About Ψ i
Start W = about (types W [ ⟨ start ⟩I ]T) (partial (at-start W))

Finish : ∀ {Ψ} → Line Ψ i → About Ψ i
Finish W = about (types W [ ⟨ finish ⟩I ]T) (partial (at-finish W))

-- Where the line stays the same, an element keeps its value.
Kept : ∀ {Ψ} (W : Line Ψ i) (t : Tm (cube Ψ) (types W [ ⟨ start ⟩I ]T)) → Partly (at-start W) t → Partly (at-finish W) (carried W t) → Prop
Kept W t x y = valued (Finish W) (carried W t) y ≡ valued (Start W) t x

-- The value of a carried element
record Carried {Ψ} (W : Line Ψ i) (t : Tm (cube Ψ) (types W [ ⟨ start ⟩I ]T)) (g : Good (partial (at-start W)) t) : Set (lev i) where
  constructor carried-to
  field
    its : Partly (at-finish W) (carried W t)
    its-kept : ∀ Φ (ρ : Φ ⇒ Ψ) → stays-where W [ ρ ]I ≡ finish → Kept (W ∣ˡ ρ) (t [ ρ ] refl) (val g Φ ρ) (partly-shift its Φ ρ)
open Carried public

carried-equal : ∀ {Ψ} {W : Line Ψ i} {t g} {c d : Carried W t g} → its c ≡ its d → c ≡ d
carried-equal refl = refl

carried-shift : ∀ {Ψ} (W : Line Ψ i) t g → Carried W t g → ∀ Φ (ρ : Φ ⇒ Ψ) → Carried (W ∣ˡ ρ) (t [ ρ ] refl) (g ∣ᵍ ρ)
its (carried-shift W t g c Φ ρ) = partly-shift (its c) Φ ρ
its-kept (carried-shift W t g c Φ ρ) Φ' δ f = trans (cong (valued (Finish (W ∣ˡ (ρ ∘ δ))) (carried (W ∣ˡ (ρ ∘ δ)) (t [ ρ ∘ δ ] refl))) (partly-∘ (its c) Φ ρ Φ' δ)) (its-kept c Φ' (ρ ∘ δ) f)

module _ {Ψ} (W : Line Ψ i) (t : Tm (cube Ψ) (types W [ ⟨ start ⟩I ]T)) where
  kept-type : stays-where W ≡ finish → Start W ≡ Finish W
  kept-type f = same-ends W Ψ id f

  keep : stays-where W ≡ finish → Partly (at-start W) t → Partly (at-finish W) (carried W t)
  keep f x = renamed (partial (at-finish W)) {id} (sym (transp-reached {A = types W} {stays-where W} {unchanging W} {t} {d = refl} f)) (moved-to (kept-type f) t x)

  keep-kept : (f : stays-where W ≡ finish) (x : Partly (at-start W) t) → Kept W t x (keep f x)
  keep-kept f x = trans (sym (valued-same {X = Finish W} (sym (transp-reached {A = types W} {stays-where W} {unchanging W} {t} {d = refl} f)) refl)) (sym (valued-moved (kept-type f) t x))

  only-kept : stays-where W ≡ finish → ∀ {x y z} → Kept W t x y → Kept W t x z → y ≡ z
  only-kept f k k' = from-valued {X = Finish W} (trans k (sym k'))

-- What replacing places does to an element with its type
along-place : ∀ {Ψ Φ} {V V' : Valued Ψ i} (ρ : Φ ⇒ Ψ) → V ≡ V' → V ∣ᵛ ρ ≡ V' ∣ᵛ ρ
along-place ρ refl = refl

-- If the carried element is known in a region, it is completed from there and from where the line stays the same.
module _ {Ψ} (v : Variables) (W : Line Ψ i) (t : Tm (cube Ψ) (types W [ ⟨ start ⟩I ]T)) (g : Good (partial (at-start W)) t) (K : Region Ψ)
  (m : ∀ Φ (ρ : Φ ⇒ Ψ) → covers K Φ ρ ≡ true → Carried (W ∣ˡ ρ) (t [ ρ ] refl) (g ∣ᵍ ρ))
  (b : ∀ Φ (ρ : Φ ⇒ Ψ) f Φ' (δ : Φ' ⇒ Φ) → carried-shift (W ∣ˡ ρ) (t [ ρ ] refl) (g ∣ᵍ ρ) (m Φ ρ f) Φ' δ ≡ m Φ' (ρ ∘ δ) (covers-stays K Φ ρ f Φ' δ)) where
  private
    F = partial (at-finish W)

    from-element : Part F (carried W t)
    from-element = part K (λ Φ ρ f → its (m Φ ρ f)) (λ Φ ρ f Φ' δ → cong its (b Φ ρ f Φ' δ))

    from-line : Part F (carried W t)
    known-on from-line = face-region (stays-where W)
    known from-line Φ ρ f = keep (W ∣ˡ ρ) (t [ ρ ] refl) (when-reached (decide Φ (stays-where W [ ρ ]I)) f) (val g Φ ρ)
    known-shift from-line Φ ρ f Φ' δ = only-kept (W ∣ˡ (ρ ∘ δ)) (t [ ρ ∘ δ ] refl) (cong (_[ δ ]I) reaches)
        (trans (along-place δ (keep-kept (W ∣ˡ ρ) (t [ ρ ] refl) reaches (val g Φ ρ))) (cong (valued (Start (W ∣ˡ (ρ ∘ δ))) (t [ ρ ∘ δ ] refl)) (val-shift g Φ ρ Φ' δ)))
        (keep-kept (W ∣ˡ (ρ ∘ δ)) (t [ ρ ∘ δ ] refl) (cong (_[ δ ]I) reaches) (val g Φ' (ρ ∘ δ)))
      where
      reaches = when-reached (decide Φ (stays-where W [ ρ ]I)) f

    agree : ∀ Φ (ρ : Φ ⇒ Ψ) f h → known from-element Φ ρ f ≡ known from-line Φ ρ h
    agree Φ ρ f h = only-kept (W ∣ˡ ρ) (t [ ρ ] refl) reaches
        (trans (cong (valued (Finish (W ∣ˡ ρ)) (carried (W ∣ˡ ρ) (t [ ρ ] refl))) (sym (partly-id (at-finish W ∥ ρ) (its (m Φ ρ f))))) (its-kept (m Φ ρ f) Φ id reaches))
        (keep-kept (W ∣ˡ ρ) (t [ ρ ] refl) reaches (val g Φ ρ))
      where
      reaches = when-reached (decide Φ (stays-where W [ ρ ]I)) h

    all-known : Part F (carried W t)
    all-known = both-parts from-element from-line agree

  carried-from : Carried W t g
  its carried-from = completed (partial-completion (at-finish W)) Ψ id (carried W t) all-known (λ _ → v)
  its-kept carried-from Φ ρ f = trans (cong (valued (Finish (W ∣ˡ ρ)) (carried (W ∣ˡ ρ) (t [ ρ ] refl))) (trans (completed-shift (partial-completion (at-finish W)) Ψ id (carried W t) all-known (λ _ → v) Φ ρ (λ _ → v))
      (trans (completed-reached (partial-completion (at-finish W)) Φ ρ (carried W t [ ρ ] refl) (all-known ∣ᵖ ρ) (λ _ → v) (second-or {covers K Φ ρ} h)) (known-second from-element from-line agree Φ ρ _ h))))
      (keep-kept (W ∣ˡ ρ) (t [ ρ ] refl) (when-reached (decide Φ (stays-where W [ ρ ]I)) h) (val g Φ ρ))
    where
    h = then-reached (decide Φ (stays-where W [ ρ ]I)) f

  carried-from-shift : ∀ Φ (ρ : Φ ⇒ Ψ) → partly-shift (its carried-from) Φ ρ ≡ completed (partial-completion (at-finish W)) Φ ρ (carried W t [ ρ ] refl) (all-known ∣ᵖ ρ) (λ _ → v)
  carried-from-shift Φ ρ = completed-shift (partial-completion (at-finish W)) Ψ id (carried W t) all-known (λ _ → v) Φ ρ (λ _ → v)

  carried-from-there : (f : covers K Ψ id ≡ true) → carried-from ≡ m Ψ id f
  carried-from-there f = carried-equal (trans (completed-reached (partial-completion (at-finish W)) Ψ id (carried W t) all-known (λ _ → v) (first-or f)) (known-first from-element from-line agree Ψ id _ f))

-- Carrying what is known is enough.
module _ {Ψ} (W : Line Ψ i) where
  CarriedKnown : Set (lev i)
  CarriedKnown = ∀ Φ (ρ : Φ ⇒ Ψ) {t} (x : holds (at-start W) Φ ρ t) → Carried (W ∣ˡ ρ) t (known-good (at-start W ∥ ρ) (spread (at-start W ∥ ρ) x))

  carried-along : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t} {g h : Good (at-start W ∥ ρ) t} → g ≡ h → Carried (W ∣ˡ ρ) t (known-good (at-start W ∥ ρ) g) → Carried (W ∣ˡ ρ) t (known-good (at-start W ∥ ρ) h)
  carried-along {Φ} {ρ} {t} e c = carry₀ (λ h _ → Carried (W ∣ˡ ρ) t (known-good (at-start W ∥ ρ) h)) c e

  carried-good : CarriedKnown → ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (at-start W ∥ ρ) t) → Carried (W ∣ˡ ρ) t (known-good (at-start W ∥ ρ) g)
  carried-good h Φ ρ t g = carried-along (spread-val g) (h Φ ρ (val g Φ id))

  CarriedKnownShift : CarriedKnown → Prop (lev i)
  CarriedKnownShift h = ∀ Φ (ρ : Φ ⇒ Ψ) {t} (x : holds (at-start W) Φ ρ t) Φ' (δ : Φ' ⇒ Φ) →
    partly-shift (its (h Φ ρ x)) Φ' δ ≡ its (carried-good h Φ' (ρ ∘ δ) (t [ δ ] refl) (spread (at-start W ∥ ρ) x ∣ᵍ δ))

module PartialCarry {Ψ} (W : Line Ψ i) (from-known : CarriedKnown W) (from-known-shift : CarriedKnownShift W from-known) where
  module Known = Results (at-start W) (λ Φ ρ → Carried (W ∣ˡ ρ)) (λ Φ ρ → carried-shift (W ∣ˡ ρ))

  completing : Known.Completing
  completing = record
    { completed-from = λ v Φ ρ t g K m b → carried-from v (W ∣ˡ ρ) t g K m b
    ; completed-from-shift = λ v Φ ρ t g K m b Φ' δ → carried-equal (carried-from-shift v (W ∣ˡ ρ) t g K m b Φ' δ)
    ; completed-from-reached = λ v Φ ρ t g K m b f → carried-from-there v (W ∣ˡ ρ) t g K m b f
    }

  good-shift : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (at-start W ∥ ρ) t) Φ' (δ : Φ' ⇒ Φ) → carried-shift (W ∣ˡ ρ) t _ (carried-good W from-known Φ ρ t g) Φ' δ ≡ carried-good W from-known Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)
  good-shift Φ ρ t g Φ' δ = moved (val g Φ id) (spread-val g)
    where
    moved : ∀ x {g} (e : spread (at-start W ∥ ρ) x ≡ g) → carried-shift (W ∣ˡ ρ) t _ (carried-along W e (from-known Φ ρ x)) Φ' δ ≡ carried-good W from-known Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)
    moved x refl = carried-equal (from-known-shift Φ ρ x Φ' δ)

  module Every = Known.From (carried-good W from-known) good-shift completing
  module Onward {Φ : Cube} (ρ : Φ ⇒ Ψ) = Later (at-start W) (λ Φ ρ → Carried (W ∣ˡ ρ)) (λ Φ ρ → carried-shift (W ∣ˡ ρ)) (carried-good W from-known) good-shift completing ρ

  carry-part : ∀ {t} → Partly (at-start W) t → Partly (at-finish W) (carried W t)
  carry-part x = its (Every.result-at Ψ id (spread (partial (at-start W)) x))

  carry-part-kept : ∀ {t} (x : Partly (at-start W) t) → stays-where W ≡ finish → Kept W t x (carry-part x)
  carry-part-kept {t} x f = trans (cong (valued (Finish W) (carried W t)) (sym (partly-id (at-finish W) (carry-part x))))
    (trans (its-kept (Every.result-at Ψ id (spread (partial (at-start W)) x)) Ψ id f) (cong (valued (Start W) t) (partly-id (at-start W) x)))

  carry-part-known : ∀ {t} (x : holds (at-start W) Ψ id t) → carry-part (known-value x) ≡ its (from-known Ψ id x)
  carry-part-known {t} x = cong its (trans (Every.result-at-known Ψ id (spread (at-start W) x)) (again (shift-id (at-start W) Ψ id t x) (spread-val (spread (at-start W) x))))
    where
    again : ∀ {y} → y ≡ x → (e : spread (at-start W) y ≡ spread (at-start W) x) → carried-along W {ρ = id} e (from-known Ψ id y) ≡ from-known Ψ id x
    again refl e = refl

module _ {Ψ} (W : Line Ψ i) (from-known : CarriedKnown W) (from-known-shift : CarriedKnownShift W from-known) {Φ : Cube} (ρ : Φ ⇒ Ψ) where
  private
    module Here = PartialCarry W from-known from-known-shift
    module There = PartialCarry (W ∣ˡ ρ) (λ Φ' δ x → from-known Φ' (ρ ∘ δ) x) (λ Φ' δ x → from-known-shift Φ' (ρ ∘ δ) x)

  carry-part-shift : ∀ {t} (x : Partly (at-start W) t) → partly-shift (Here.carry-part x) Φ ρ ≡ There.carry-part (partly-shift x Φ ρ)
  carry-part-shift {t} x = trans (cong its (trans (Here.Every.result-at-shift Ψ id (spread (partial (at-start W)) x) Φ ρ) (Here.Onward.same-results ρ Φ id (spread (partial (at-start W)) x ∣ᵍ ρ))))
      (same-value (sym (spread-val (spread (partial (at-start W)) x ∣ᵍ ρ))))
    where
    same-value : ∀ {g h} → g ≡ h → its (There.Every.result-at Φ id g) ≡ its (There.Every.result-at Φ id h)
    same-value refl = refl
