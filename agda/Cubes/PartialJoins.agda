import Cubes.Decisions

module Cubes.PartialJoins (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Cubes.Base Variables
open import Cubes.Parts Variables
open import Cubes.Kan Variables
open import Cubes.Partial Variables
open import Cubes.Joining Variables decisions

-- The values of the compositions with a base that is known, each over its own cube
module _ {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) where
  JoinedPart : ∀ Φ (ρ : Φ ⇒ Ψ) t → Good (partial (H ∥ ρ)) t → Set (lev i)
  JoinedPart Φ ρ t g = Joined (partial (H ∥ ρ)) Φ id t g

  joined-part-shift : ∀ Φ (ρ : Φ ⇒ Ψ) t g → JoinedPart Φ ρ t g → ∀ Φ' (δ : Φ' ⇒ Φ) → JoinedPart Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)
  joined-part-shift Φ ρ t g J Φ' δ = over-own {L = partial (H ∥ ρ)} {ρ = δ} (joined-shift (partial (H ∥ ρ)) Φ id t g J Φ' δ)

  KnownJoined : ∀ Φ (ρ : Φ ⇒ Ψ) t → Good (H ∥ ρ) t → Set (lev i)
  KnownJoined Φ ρ t g = JoinedPart Φ ρ t (known-good (H ∥ ρ) g)

  joined-along : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t} {g h : Good (H ∥ ρ) t} → g ≡ h → KnownJoined Φ ρ t g → KnownJoined Φ ρ t h
  joined-along {Φ} {ρ} {t} e J = carry₀ (λ h _ → KnownJoined Φ ρ t h) J e

  FromValue : Set (lev i)
  FromValue = ∀ Φ (ρ : Φ ⇒ Ψ) {t} (x : holds H Φ ρ t) → KnownJoined Φ ρ t (spread (H ∥ ρ) x)

  from-good : FromValue → ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (H ∥ ρ) t) → KnownJoined Φ ρ t g
  from-good from-value Φ ρ t g = joined-along (spread-val g) (from-value Φ ρ (val g Φ id))

  FromValueShift : FromValue → Prop (lev i)
  FromValueShift from-value = ∀ Φ (ρ : Φ ⇒ Ψ) {t} (x : holds H Φ ρ t) Φ' (δ : Φ' ⇒ Φ) →
    joined-part-shift Φ ρ t _ (from-value Φ ρ x) Φ' δ ≡ from-good from-value Φ' (ρ ∘ δ) (t [ δ ] refl) (spread (H ∥ ρ) x ∣ᵍ δ)

-- The values of compositions whose base may not be known yet
module PartialJoins {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) (from-value : FromValue H) (from-value-shift : FromValueShift H from-value) where
  module Known = Results H (JoinedPart H) (joined-part-shift H)

  completing : Known.Completing
  completing = record
    { completed-from = λ v Φ ρ t g K m b → joined-from (partial (H ∥ ρ)) (partial-completion (H ∥ ρ)) v Φ id t g K (λ Φ' δ f → from-own {L = partial (H ∥ ρ)} {ρ = δ} (m Φ' δ f)) (λ Φ' δ f Φ'' ε → own-belongs Φ ρ (δ ∘ ε) (b Φ' δ f Φ'' ε))
    ; completed-from-shift = λ v Φ ρ t g K m b Φ' δ → joined-equal (partial (H ∥ (ρ ∘ δ))) _ _ λ _ _ _ → refl
    ; completed-from-reached = λ v Φ ρ t g K m b f → joined-from-there (partial (H ∥ ρ)) (partial-completion (H ∥ ρ)) v Φ id t g K (λ Φ' δ f → from-own {L = partial (H ∥ ρ)} {ρ = δ} (m Φ' δ f)) (λ Φ' δ f Φ'' ε → own-belongs Φ ρ (δ ∘ ε) (b Φ' δ f Φ'' ε)) f
    }
    where
    own-belongs : ∀ Φ (ρ : Φ ⇒ Ψ) {Φ'} (δ : Φ' ⇒ Φ) {t g} {J J' : JoinedPart H Φ' (ρ ∘ δ) t g} → J ≡ J' → _≡_ {A = Joined (partial (H ∥ ρ)) Φ' δ t g} (from-own {L = partial (H ∥ ρ)} {ρ = δ} J) (from-own {L = partial (H ∥ ρ)} {ρ = δ} J')
    own-belongs Φ ρ δ refl = refl

  from-good-shift : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (H ∥ ρ) t) Φ' (δ : Φ' ⇒ Φ) → joined-part-shift H Φ ρ t _ (from-good H from-value Φ ρ t g) Φ' δ ≡ from-good H from-value Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)
  from-good-shift Φ ρ t g Φ' δ = moved (val g Φ id) (spread-val g)
    where
    moved : ∀ x {g} (e : spread (H ∥ ρ) x ≡ g) → joined-part-shift H Φ ρ t _ (joined-along H e (from-value Φ ρ x)) Φ' δ ≡ from-good H from-value Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)
    moved x refl = from-value-shift Φ ρ x Φ' δ

  module Every = Known.From (from-good H from-value) from-good-shift completing
  module Onward {Φ : Cube} (ρ : Φ ⇒ Ψ) = Later H (JoinedPart H) (joined-part-shift H) (from-good H from-value) from-good-shift completing ρ

  join-part : (O : Open (partial H)) → Partly H (composed O)
  join-part O = join-of (Every.result-at Ψ id (base O)) Ψ id (its-sides O)

  join-part-reached : (O : Open (partial H)) (f : reached O ≡ finish) → renamed (partial H) {id} (composition-reached O f) (join-part O) ≡ last-side O f
  join-part-reached O f = join-of-reached (Every.result-at Ψ id (base O)) Ψ id (its-sides O) f

  same-join : ∀ {t g} {J J' : JoinedPart H Ψ id t g} → J ≡ J' → ∀ O → join-of J Ψ id O ≡ join-of J' Ψ id O
  same-join refl O = refl

  -- At a known base it is the value from there.
  join-part-known : ∀ {t} (x : holds H Ψ id t) (O : SidesOf (partial H) t (known-good H (spread H x))) → join-part (with-base O) ≡ join-of (from-value Ψ id x) Ψ id O
  join-part-known {t} x O = same-join (trans (Every.result-at-known Ψ id (spread H x)) (again (shift-id H Ψ id t x) (spread-val (spread H x)))) O
    where
    again : ∀ {y} → y ≡ x → (e : spread H y ≡ spread H x) → joined-along H {ρ = id} e (from-value Ψ id y) ≡ from-value Ψ id x
    again refl e = refl

-- Composing over a cube and then replacing its places is composing what was replaced.
module _ {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) (from-value : FromValue H) (from-value-shift : FromValueShift H from-value) {Φ : Cube} (ρ : Φ ⇒ Ψ) where
  private
    module Here = PartialJoins H from-value from-value-shift
    module There = PartialJoins (H ∥ ρ) (λ Φ' δ x → from-value Φ' (ρ ∘ δ) x) (λ Φ' δ x → from-value-shift Φ' (ρ ∘ δ) x)

  join-part-shift : (O : Open (partial H)) → partly-shift (Here.join-part O) Φ ρ ≡ There.join-part (O ∣ᵒ ρ)
  join-part-shift O = trans (join-of-shift (Here.Every.result-at Ψ id (base O)) Ψ id (its-sides O) Φ ρ)
    (There.same-join (trans (Here.Every.result-at-shift Ψ id (base O) Φ ρ) (Here.Onward.same-results ρ Φ id (base O ∣ᵍ ρ))) (its-sides (O ∣ᵒ ρ)))
