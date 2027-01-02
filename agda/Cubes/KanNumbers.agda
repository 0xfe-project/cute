import Cubes.Decisions

module Cubes.KanNumbers (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Kan
open import Syntax.NumberOperations
open import Cubes.Base Variables
open import Cubes.Decisions Variables
open Decisions decisions
open import Cubes.Impossible Variables
open import Cubes.Regions Variables
open import Cubes.Parts Variables
open import Cubes.Kan Variables
open import Cubes.Joining Variables decisions
open import Cubes.Heads Variables decisions
open import Cubes.Corners Variables decisions using (true-on-face)
open import Cubes.Recursion Variables

numbers-completion : ∀ Ψ → Completion (Numbers-over Ψ)
completed (numbers-completion Ψ) Φ ρ t P v = in-region-or t (known-on P) v (known P) (known-shift P) (whether (covers (known-on P) Φ id))
completed-shift (numbers-completion Ψ) Φ ρ t P v Φ' δ v' = in-region-shift t (known-on P) v (known P) (known-shift P) (whether (covers (known-on P) Φ id)) Φ' δ v' (whether (covers (known-on P) Φ' δ))
completed-reached (numbers-completion Ψ) Φ ρ t P v f = in-region-reached t (known-on P) v (known P) (known-shift P) (whether (covers (known-on P) Φ id)) f

number-known? : ∀ {Ψ n} → Number Ψ n → Bool
number-known? ze-number = true
number-known? (su-number _) = true
number-known? (unknown-number _ _ _ _ _) = false

number-known-stays : ∀ {Ψ n} (x : Number Ψ n) → number-known? x ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ) → number-known? (number-shift x Φ ρ) ≡ true
number-known-stays ze-number e Φ ρ = refl
number-known-stays (su-number _) e Φ ρ = refl

number-not-known : ∀ {Ψ n} (x : Number Ψ n) → (number-known? x ≡ true → ⊥ᵖ) → Variables
number-not-known ze-number no = no-proof (no refl)
number-not-known (su-number _) no = no-proof (no refl)
number-not-known (unknown-number v _ _ _ _) no = v

module NumberHeads (Ψ : Cube) = Heads (Numbers-over Ψ) number-known? (λ x e Φ' δ → number-known-stays x e Φ' δ) number-not-known

Counted : Cube → Set
Counted Φ = Worth (Numbers-over Φ)

is-su? : ∀ {Ψ n} → Number Ψ n → Bool
is-su? (su-number _) = true
is-su? _ = false

is-su-stays : ∀ {Ψ n} (x : Number Ψ n) → is-su? x ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ) → is-su? (number-shift x Φ ρ) ≡ true
is-su-stays (su-number _) e Φ ρ = refl

not-equal : ∀ {Φ} {X Y : Counted Φ} → X ≡ Y → is-su? (its-value X) ≡ false → is-su? (its-value Y) ≡ true → ⊥ᵖ
not-equal refl e e' = apart (trans (sym e) e')
  where
  apart : false ≡ true → ⊥ᵖ
  apart ()

-- A number on a line that is known begins like the number at the start of the line.
line-ze : ∀ {Φ t} (x : Number (Φ +) t) → number-known? x ≡ true → _≡_ {A = Counted Φ} (worth (t [ ⟨ start ⟩I ] refl) (number-shift x Φ ⟨ start ⟩I)) (worth (ze refl) ze-number) → _≡_ {A = Counted (Φ +)} (worth t x) (worth (ze refl) ze-number)
line-ze ze-number e s = refl
line-ze (su-number _) e s = nothing-equal (not-equal (sym s) refl refl)

line-su : ∀ {Φ t n} (x : Number (Φ +) t) (m : Number Φ n) → number-known? x ≡ true → _≡_ {A = Counted Φ} (worth (t [ ⟨ start ⟩I ] refl) (number-shift x Φ ⟨ start ⟩I)) (worth (su n refl) (su-number m)) → is-su? x ≡ true
line-su ze-number m e s = no-proof (not-equal s refl refl)
line-su (su-number _) m e s = refl

before : ∀ {Ψ n} (x : Number Ψ n) → is-su? x ≡ true → Number Ψ (number-before n)
before (su-number m) e = m

before-shift : ∀ {Ψ n} (x : Number Ψ n) e Φ (ρ : Φ ⇒ Ψ) → number-shift (before x e) Φ ρ ≡ before (number-shift x Φ ρ) (is-su-stays x e Φ ρ)
before-shift (su-number m) e Φ ρ = refl

before-same : ∀ {Ψ n} {x y : Number Ψ n} {e e'} → x ≡ y → before x e ≡ before y e'
before-same refl = refl

su-before : ∀ {Ψ n} (x : Number Ψ n) (e : is-su? x ≡ true) → _≡_ {A = Counted Ψ} (worth n x) (worth (su (number-before n) refl) (su-number (before x e)))
su-before (su-number m) e = refl

carried-before : ∀ {Ψ m n} (x : Number Ψ m) (e : su m refl ≡ n) {y : Number Ψ n} {h} → carry₀ (λ v _ → Number Ψ v) (su-number x) e ≡ y → carry₀ (λ v _ → Number Ψ v) x (cong number-before e) ≡ before y h
carried-before x refl refl = refl

carried-su : ∀ {Ψ} {m n : Tm (cube Ψ) ℕ} (x : Number Ψ m) (e : m ≡ n) → carry₀ (λ v _ → Number Ψ v) (su-number x) (cong (λ t → su t refl) e) ≡ su-number (carry₀ (λ v _ → Number Ψ v) x e)
carried-su x refl = refl

other-sides : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u u' : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ}
  {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} {b' : a [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl} → u ≡ u' →
  comp {A = ℕ} {r} {s} c u a b refl ≡ comp {A = ℕ} {r} {s} c u' a b' refl
other-sides refl = refl

all-known : ∀ {Ψ a g} → SidesOf (Numbers-over Ψ) a g → Bool
all-known {Ψ} O = NumberHeads.all-heads Ψ {ρ = id} O

known-side : ∀ {Ψ a g} (O : SidesOf (Numbers-over Ψ) a g) → all-known O ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ +) f → number-known? (side (sides-at-face O) Φ ρ f) ≡ true
known-side {Ψ} O = NumberHeads.each-head Ψ {ρ = id} O

-- Sides that start at zero
module FromZero {Ψ : Cube} (O : SidesOf (Numbers-over Ψ) (ze refl) good-ze) (h : all-known O ≡ true) where
  open Lines O

  ze-side : ∀ Φ (ρ : Φ ⇒ Ψ +) f → _≡_ {A = Counted Φ} (side-worth Φ ρ f) (worth (ze refl) ze-number)
  ze-side Φ ρ f = trans (sym (side-on-line Φ ρ f)) (cong (λ X → at-place {L = Numbers-over (Φ +)} X ⟨ qI [ ρ ]I ⟩I)
    (line-ze (its-value (line-worth Φ (pI ∘ ρ) (reached-below ρ f))) (known-side O h (Φ +) _ _) (line-starts Φ (pI ∘ ρ) (reached-below ρ f))))

  ze-sides : term-at O ≡ ze refl
  ze-sides = same-on-face (Ψ +) (along-at O) (term-at O) (ze refl) λ Φ ρ f → cong term (ze-side Φ ρ f)

  ze-composed : composed (with-base O) ≡ ze refl
  ze-composed = other-sides {r = reached-at O} {along-at O} {stays-at O} {term-at O} {ze refl} {ze refl} {agrees-at O} {refl} ze-sides

  ze-join : Number Ψ (composed (with-base O))
  ze-join = renamed (Numbers-over Ψ) {id} (sym ze-composed) ze-number

  ze-join-reached : (f : reached-at O ≡ finish) → renamed (Numbers-over Ψ) {id} (composition-reached (with-base O) f) ze-join ≡ last-side (with-base O) f
  ze-join-reached f = trans (renamed-twice (Numbers-over Ψ) {id} (sym ze-composed) (composition-reached (with-base O) f) ze-number)
    (from-worth {L = Numbers-over Ψ} (sym (ze-side Ψ (id ,I finish) _)) _)

-- Sides that start at a successor
module FromSuccessor {Ψ : Cube} {n : Tm (cube Ψ) ℕ} {g : Good (Numbers-over Ψ) n} (O : SidesOf (Numbers-over Ψ) (su n refl) (good-su g)) (h : all-known O ≡ true) where
  open Lines O

  su-side : ∀ Φ (ρ : Φ ⇒ Ψ +) f → is-su? (side (sides-at-face O) Φ ρ f) ≡ true
  su-side Φ ρ f = same-kind (side-on-line Φ ρ f) (is-su-stays (its-value line) (line-su (its-value line) (val g Φ (pI ∘ ρ)) (known-side O h (Φ +) _ _) (line-starts Φ (pI ∘ ρ) (reached-below ρ f))) Φ ⟨ qI [ ρ ]I ⟩I)
    where
    line = line-worth Φ (pI ∘ ρ) (reached-below ρ f)
    same-kind : ∀ {X Y : Counted Φ} → X ≡ Y → is-su? (its-value X) ≡ true → is-su? (its-value Y) ≡ true
    same-kind refl e = e

  sides-before : SidesOf (Numbers-over Ψ) n g
  sides-before = sides-of {reached-at = reached-at O} {along-at O} (stays-at O) {number-before (term-at O)}
    (sides (λ Φ ρ f → before (side (sides-at-face O) Φ ρ f) (su-side Φ ρ f))
      (λ Φ ρ f Φ' δ → trans (before-shift (side (sides-at-face O) Φ ρ f) (su-side Φ ρ f) Φ' δ) (before-same (side-shift (sides-at-face O) Φ ρ f Φ' δ))))
    (cong number-before (agrees-at O))
    (λ Φ ρ f → carried-before (val g Φ ρ) _ (meets-at O Φ ρ f))

  su-sides : term-at O ≡ su (number-before (term-at O)) refl
  su-sides = same-on-face (Ψ +) (along-at O) (term-at O) (su (number-before (term-at O)) refl) λ Φ ρ f → cong term (su-before (side (sides-at-face O) Φ ρ f) (su-side Φ ρ f))

  su-composed : composed (with-base O) ≡ su (composed (with-base sides-before)) refl
  su-composed = other-sides {r = reached-at O} {along-at O} {stays-at O} {term-at O} {su (number-before (term-at O)) refl} {su n refl} {agrees-at O} {cong (λ t → su t refl) (cong number-before (agrees-at O))} su-sides

  su-join : Number Ψ (composed (with-base sides-before)) → Number Ψ (composed (with-base O))
  su-join x = renamed (Numbers-over Ψ) {id} (sym su-composed) (su-number x)

  su-join-reached : (x : Number Ψ (composed (with-base sides-before))) (f : reached-at O ≡ finish) → renamed (Numbers-over Ψ) {id} (composition-reached (with-base sides-before) f) x ≡ last-side (with-base sides-before) f →
    renamed (Numbers-over Ψ) {id} (composition-reached (with-base O) f) (su-join x) ≡ last-side (with-base O) f
  su-join-reached x f e = from-worth {L = Numbers-over Ψ} (trans (sym (same-worth {L = Numbers-over Ψ} (sym su-composed) refl)) (trans same-su (sym (su-before (last-side (with-base O) f) (su-side Ψ (id ,I finish) _))))) _
    where
    same-su : _≡_ {A = Counted Ψ} (worth (su (composed (with-base sides-before)) refl) (su-number x)) (worth (su (number-before (term-at O [ sides-finish (stays-at O) f ] refl)) refl) (su-number (last-side (with-base sides-before) f)))
    same-su = same-worth {L = Numbers-over Ψ} (cong (λ t → su t refl) (composition-reached (with-base sides-before) f)) (trans (carried-su x (composition-reached (with-base sides-before) f)) (cong su-number e))

-- The values of all compositions of numbers, by recursion on the base
JoinedNumber : ∀ Φ n → Good (Numbers-over Φ) n → Set
JoinedNumber Φ n g = Joined (Numbers-over Φ) Φ id n g

joined-number-shift : ∀ Φ n g → JoinedNumber Φ n g → ∀ Φ' (δ : Φ' ⇒ Φ) → JoinedNumber Φ' (n [ δ ] refl) (g ∣ᵍ δ)
joined-number-shift Φ n g J Φ' δ = over-own {L = Numbers-over Φ} {ρ = δ} (joined-shift (Numbers-over Φ) Φ id n g J Φ' δ)

for-zero : ∀ Φ → For (Numbers-over Φ) (numbers-completion Φ) Φ id (ze refl) good-ze
for-zero Φ = record
  { good-sides = λ Φ' δ O → all-known {Φ'} O
  ; good-stays = λ Φ' δ O h Φ'' ε → NumberHeads.all-heads-stay Φ' {ρ = id} O h ε
  ; not-good = λ Φ' δ O → NumberHeads.some-head-missing Φ' {ρ = id} O
  ; join-good = λ Φ' δ O h → FromZero.ze-join O h
  ; join-good-shift = λ Φ' δ O h Φ'' ε → renamed-shift (Numbers-over Φ') {id} (sym (FromZero.ze-composed O h)) ze-number Φ'' ε
  ; join-good-reached = λ Φ' δ O h f → FromZero.ze-join-reached O h f
  }

joined-zero : ∀ Φ → JoinedNumber Φ (ze refl) good-ze
joined-zero Φ = joined-for (Numbers-over Φ) (numbers-completion Φ) (for-zero Φ)

for-successor : ∀ Φ n g → JoinedNumber Φ n g → For (Numbers-over Φ) (numbers-completion Φ) Φ id (su n refl) (good-su g)
for-successor Φ n g J = record
  { good-sides = λ Φ' δ O → all-known {Φ'} O
  ; good-stays = λ Φ' δ O h Φ'' ε → NumberHeads.all-heads-stay Φ' {ρ = id} O h ε
  ; not-good = λ Φ' δ O → NumberHeads.some-head-missing Φ' {ρ = id} O
  ; join-good = λ Φ' δ O h → FromSuccessor.su-join {g = g ∣ᵍ δ} O h (join-of J Φ' δ (FromSuccessor.sides-before {g = g ∣ᵍ δ} O h))
  ; join-good-shift = λ Φ' δ O h Φ'' ε → trans (renamed-shift (Numbers-over Φ') {id} (sym (FromSuccessor.su-composed {g = g ∣ᵍ δ} O h)) _ Φ'' ε)
      (cong (λ x → renamed (Numbers-over Φ'') {id} (cong (λ t → t [ ε ] refl) (sym (FromSuccessor.su-composed {g = g ∣ᵍ δ} O h))) (su-number x)) (join-of-shift J Φ' δ (FromSuccessor.sides-before {g = g ∣ᵍ δ} O h) Φ'' ε))
  ; join-good-reached = λ Φ' δ O h f → FromSuccessor.su-join-reached {g = g ∣ᵍ δ} O h _ f (join-of-reached J Φ' δ (FromSuccessor.sides-before {g = g ∣ᵍ δ} O h) f)
  }

joined-successor : ∀ Φ n g → JoinedNumber Φ n g → JoinedNumber Φ (su n refl) (good-su g)
joined-successor Φ n g J = joined-for (Numbers-over Φ) (numbers-completion Φ) (for-successor Φ n g J)

module NumberRecursion (Ψ : Cube) where
  Result : ∀ Φ (ρ : Φ ⇒ Ψ) n → Good (Numbers-over Φ) n → Set
  Result Φ ρ = JoinedNumber Φ
  result-shift : ∀ Φ (ρ : Φ ⇒ Ψ) n g → Result Φ ρ n g → ∀ Φ' (δ : Φ' ⇒ Φ) → Result Φ' (ρ ∘ δ) (n [ δ ] refl) (g ∣ᵍ δ)
  result-shift Φ ρ = joined-number-shift Φ
  module Base = Recursion Result result-shift (λ Φ ρ n g r Φ' δ Φ'' ε → refl)
  open Base public using (Results; res; res-shift; later; Completing)

  zero-shift : ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (δ : Φ' ⇒ Φ) → joined-number-shift Φ (ze refl) good-ze (joined-zero Φ) Φ' δ ≡ joined-zero Φ'
  zero-shift Φ ρ Φ' δ = joined-equal (Numbers-over Φ') _ _ λ _ _ _ → refl

  successor : ∀ Φ (ρ : Φ ⇒ Ψ) n g → Results Φ ρ n g → JoinedNumber Φ (su n refl) (good-su g)
  successor Φ ρ n g r = joined-successor Φ n g (res r Φ id)

  successor-shift : ∀ Φ (ρ : Φ ⇒ Ψ) n g (r : Results Φ ρ n g) Φ' (δ : Φ' ⇒ Φ) → joined-number-shift Φ (su n refl) (good-su g) (successor Φ ρ n g r) Φ' δ ≡ successor Φ' (ρ ∘ δ) (n [ δ ] refl) (g ∣ᵍ δ) (later r δ)
  successor-shift Φ ρ n g r Φ' δ = trans (joined-equal (Numbers-over Φ') _ (joined-successor Φ' (n [ δ ] refl) (g ∣ᵍ δ) (joined-number-shift Φ n g (res r Φ id) Φ' δ)) λ _ _ _ → refl)
    (cong (joined-successor Φ' (n [ δ ] refl) (g ∣ᵍ δ)) (res-shift r Φ id Φ' δ))

  completing : Completing
  completing = record
    { completed = λ v Φ ρ n g K m b → joined-from (Numbers-over Φ) (numbers-completion Φ) v Φ id n g K (λ Φ' δ f → from-own {L = Numbers-over Φ} {ρ = δ} (m Φ' δ f)) (λ Φ' δ f Φ'' ε → own-belongs (b Φ' δ f Φ'' ε))
    ; completed-shift = λ v Φ ρ n g K m b Φ' δ → joined-equal (Numbers-over Φ') _ _ λ _ _ _ → refl
    ; completed-reached = λ v Φ ρ n g K m b f → joined-from-there (Numbers-over Φ) (numbers-completion Φ) v Φ id n g K (λ Φ' δ f → from-own {L = Numbers-over Φ} {ρ = δ} (m Φ' δ f)) (λ Φ' δ f Φ'' ε → own-belongs (b Φ' δ f Φ'' ε)) f
    }
    where
    own-belongs : ∀ {Φ Φ'} {δ : Φ' ⇒ Φ} {n g} {J J' : JoinedNumber Φ' n g} → J ≡ J' → _≡_ {A = Joined (Numbers-over Φ) Φ' δ n g} (from-own {L = Numbers-over Φ} {ρ = δ} J) (from-own {L = Numbers-over Φ} {ρ = δ} J')
    own-belongs refl = refl

  module Every = Base.Steps (λ Φ ρ → joined-zero Φ) zero-shift successor successor-shift completing
  module Onward {Φ : Cube} (ρ : Φ ⇒ Ψ) = Later Result result-shift (λ Φ ρ n g r Φ' δ Φ'' ε → refl) (λ Φ ρ → joined-zero Φ) zero-shift successor successor-shift completing ρ

every-join : ∀ Ψ {n} (g : Good (Numbers-over Ψ) n) → JoinedNumber Ψ n g
every-join Ψ g = NumberRecursion.Every.recurse Ψ Ψ id g

join-numbers : ∀ {Ψ} (O : Open (Numbers-over Ψ)) → Number Ψ (composed O)
join-numbers {Ψ} O = join-of (every-join Ψ (base O)) Ψ id (its-sides O)

join-numbers-shift : ∀ {Ψ} (O : Open (Numbers-over Ψ)) Φ (ρ : Φ ⇒ Ψ) → number-shift (join-numbers O) Φ ρ ≡ join-numbers (O ∣ᵒ ρ)
join-numbers-shift {Ψ} O Φ ρ = trans (join-of-shift (every-join Ψ (base O)) Ψ id (its-sides O) Φ ρ) (same-join (trans (NumberRecursion.Every.recurse-shift Ψ Ψ id (base O) Φ ρ) (NumberRecursion.Onward.same-results Ψ ρ Φ id (base O ∣ᵍ ρ))))
  where
  same-join : ∀ {J J' : JoinedNumber Φ (base-term O [ ρ ] refl) (base O ∣ᵍ ρ)} → J ≡ J' → join-of J Φ id (its-sides (O ∣ᵒ ρ)) ≡ join-of J' Φ id (its-sides (O ∣ᵒ ρ))
  same-join refl = refl

join-numbers-reached : ∀ {Ψ} (O : Open (Numbers-over Ψ)) (f : reached O ≡ finish) → renamed (Numbers-over Ψ) {id} (composition-reached O f) (join-numbers O) ≡ last-side O f
join-numbers-reached {Ψ} O f = join-of-reached (every-join Ψ (base O)) Ψ id (its-sides O) f

same-at : ∀ {Ψ n} {g : Good (Numbers-over Ψ) n} {J J' : JoinedNumber Ψ n g} → J ≡ J' → (O : SidesOf (Numbers-over Ψ) n g) → join-of J Ψ id O ≡ join-of J' Ψ id O
same-at refl O = refl

-- A composition of numbers that all start in the same way starts in that way.
join-numbers-ze : ∀ {Ψ} (O : SidesOf (Numbers-over Ψ) (ze refl) good-ze) (h : all-known O ≡ true) → join-numbers (with-base O) ≡ FromZero.ze-join O h
join-numbers-ze {Ψ} O h = trans (same-at (NumberRecursion.Every.recurse-ze Ψ Ψ id) O) (joined-for-good (Numbers-over Ψ) (numbers-completion Ψ) (for-zero Ψ) Ψ id O h)

join-numbers-su : ∀ {Ψ n} {g : Good (Numbers-over Ψ) n} (O : SidesOf (Numbers-over Ψ) (su n refl) (good-su g)) (h : all-known O ≡ true) →
  join-numbers (with-base O) ≡ FromSuccessor.su-join {g = g} O h (join-numbers (with-base (FromSuccessor.sides-before {g = g} O h)))
join-numbers-su {Ψ} {n} {g} O h = trans (same-at (NumberRecursion.Every.recurse-su Ψ Ψ id g) O) (joined-for-good (Numbers-over Ψ) (numbers-completion Ψ) (for-successor Ψ n g (every-join Ψ g)) Ψ id O h)
