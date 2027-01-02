import Cubes.Decisions

module Cubes.SmallMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Small
open import Syntax.Kan
open import Syntax.SmallOperations
open import Cubes.Base Variables
open import Cubes.Decisions Variables
open Decisions decisions
open import Cubes.Regions Variables using (Bool; true)
import Cubes.Forms as Forms
open import Cubes.Parts Variables
open import Cubes.Partial Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.Joining Variables decisions
open import Cubes.Heads Variables decisions
open import Cubes.PartialJoins Variables decisions
open import Cubes.NumberMoves Variables decisions using (Always)
open import Cubes.Small Variables

Units-over : ∀ Ψ → Local Ψ zero Unit
Units-over Ψ = partial (only-there Ψ)

module UnitHeads (Ψ : Cube) = Heads (Units-over Ψ) is-known? (λ x e Φ' δ → is-known-stays x e Φ' δ) if-not-known

KnownUnit : Cube → Set
KnownUnit Φ = Worth (Units-over Φ)

is-the-unit : ∀ {Φ t} (x : Partly (only-there Φ) t) → is-known? x ≡ true → _≡_ {A = KnownUnit Φ} (worth t x) (worth (unit refl) (known-value only))
is-the-unit (known-value only) e = refl

units-known : ∀ {Ψ a g} → SidesOf (Units-over Ψ) a g → Bool
units-known {Ψ} O = UnitHeads.all-heads Ψ {ρ = id} O

the-unit : ∀ Ψ → Good (Units-over Ψ) (unit refl)
the-unit Ψ = known-good (only-there Ψ) (spread (only-there Ψ) only)

-- A composition of the only element of the unit type is that element.
module FromUnit {Ψ : Cube} (O : SidesOf (Units-over Ψ) (unit refl) (the-unit Ψ)) (h : units-known O ≡ true) where
  unit-side : ∀ Φ (ρ : Φ ⇒ Ψ +) f → _≡_ {A = KnownUnit Φ} (worth _ (side (sides-at-face O) Φ ρ f)) (worth (unit refl) (known-value only))
  unit-side Φ ρ f = is-the-unit (side (sides-at-face O) Φ ρ f) (UnitHeads.each-head Ψ {ρ = id} O h Φ ρ f)

  unit-sides : term-at O ≡ unit refl
  unit-sides = same-on-face (Ψ +) (along-at O) (term-at O) (unit refl) λ Φ ρ f → cong term (unit-side Φ ρ f)

  unit-composed : composed (with-base O) ≡ unit refl
  unit-composed = same {r = reached-at O} {along-at O} {stays-at O} {b = agrees-at O} {refl} unit-sides
    where
    same : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u u' : Tm (Γ ▷I ▷F s) Unit} {a : Tm Γ Unit} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} {b' : a [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl} → u ≡ u' →
      comp {A = Unit} {r} {s} c u a b refl ≡ comp {A = Unit} {r} {s} c u' a b' refl
    same refl = refl

  unit-join : Partly (only-there Ψ) (composed (with-base O))
  unit-join = renamed (Units-over Ψ) {id} (sym unit-composed) (known-value only)

  unit-join-reached : (f : reached-at O ≡ finish) → renamed (Units-over Ψ) {id} (composition-reached (with-base O) f) unit-join ≡ last-side (with-base O) f
  unit-join-reached f = trans (renamed-twice (Units-over Ψ) {id} (sym unit-composed) (composition-reached (with-base O) f) (known-value only))
    (from-worth {L = Units-over Ψ} (sym (unit-side Ψ (id ,I finish) _)) _)

for-unit : ∀ Ψ → For (Units-over Ψ) (partial-completion (only-there Ψ)) Ψ id (unit refl) (the-unit Ψ)
for-unit Ψ = record
  { good-sides = λ Φ' δ O → units-known {Φ'} O
  ; good-stays = λ Φ' δ O h Φ'' ε → UnitHeads.all-heads-stay Φ' {ρ = id} O h ε
  ; not-good = λ Φ' δ O → UnitHeads.some-head-missing Φ' {ρ = id} O
  ; join-good = λ Φ' δ O h → FromUnit.unit-join O h
  ; join-good-shift = λ Φ' δ O h Φ'' ε → renamed-shift (Units-over Φ') {id} (sym (FromUnit.unit-composed O h)) (known-value only) Φ'' ε
  ; join-good-reached = λ Φ' δ O h f → FromUnit.unit-join-reached O h f
  }

from-the-unit : ∀ Ψ {t} (x : Only Ψ t) → Joined (Units-over Ψ) Ψ id t (known-good (only-there Ψ) (spread (only-there Ψ) x))
from-the-unit Ψ only = joined-for (Units-over Ψ) (partial-completion (only-there Ψ)) (for-unit Ψ)

from-only : ∀ Ψ → FromValue (only-there Ψ)
from-only Ψ Φ ρ = from-the-unit Φ

from-only-shift : ∀ Ψ → FromValueShift (only-there Ψ) (from-only Ψ)
from-only-shift Ψ Φ ρ only Φ' δ = joined-equal (Units-over Φ') _ _ λ _ _ _ → refl

module UnitJoins (Ψ : Cube) = PartialJoins (only-there Ψ) (from-only Ψ) (from-only-shift Ψ)

same-unit : ∀ {Ψ} (E : about Unit (Units-over Ψ) ≡ about Unit (Units-over Ψ)) (t : Tm (cube Ψ) Unit) (x : Partly (only-there Ψ) t) → x ≡ moved-to E t x
same-unit refl t x = refl

unit-moves : ∀ Ψ → Moves (Units-over Ψ)
form (unit-moves Ψ) Φ ρ = Forms.unit
still (unit-moves Ψ) Φ ρ = Always
still-shift (unit-moves Ψ) Φ ρ _ Φ' δ k = record {}
still-const (unit-moves Ψ) Φ ρ = record {}
still-same (unit-moves Ψ) Φ ρ _ = refl
move (unit-moves Ψ) Φ ρ r c h t x = renamed (Units-over Φ) {id} (sym (transp-Unit r c t refl)) x
move-shift (unit-moves Ψ) Φ ρ r c h t x Φ' δ = renamed-shift (Units-over Φ) {id} (sym (transp-Unit r c t refl)) x Φ' δ
move-reached (unit-moves Ψ) Φ ρ r c h t x f e E = trans (renamed-twice (Units-over Φ) {id} (sym (transp-Unit r c t refl)) _ x) (same-unit E t x)
join (unit-moves Ψ) Φ ρ O = UnitJoins.join-part Φ O
join-shift (unit-moves Ψ) Φ ρ O Φ' δ = join-part-shift (only-there Φ) (from-only Φ) (from-only-shift Φ) δ O
join-reached (unit-moves Ψ) Φ ρ O f = UnitJoins.join-part-reached Φ O f
complete (unit-moves Ψ) v Φ ρ t P = completed (partial-completion (only-there Ψ)) Φ ρ t P (λ _ → v)
complete-shift (unit-moves Ψ) v Φ ρ t P Φ' δ = completed-shift (partial-completion (only-there Ψ)) Φ ρ t P (λ _ → v) Φ' δ (λ _ → v)
complete-reached (unit-moves Ψ) v Φ ρ t P f = completed-reached (partial-completion (only-there Ψ)) Φ ρ t P (λ _ → v) f

unit-type : {Γᴹ : Conᴹ Γ} → Tyᴷ Γᴹ zero Unit
unit-type = ty Unitᶜ (λ Ψ γ x → unit-moves Ψ) (λ Ψ γ x Φ ρ → refl) (λ Ψ γ x Φ ρ h → refl)

Nothing-over : ∀ Ψ → Local Ψ zero Empty
Nothing-over Ψ = local (λ _ _ _ → Never) (λ _ _ _ v _ _ → v) (λ _ _ _ _ → refl) (λ _ _ _ _ _ _ _ _ → refl)

nothing-moves : ∀ Ψ → Moves (Nothing-over Ψ)
form (nothing-moves Ψ) Φ ρ = Forms.empty
still (nothing-moves Ψ) Φ ρ = Always
still-shift (nothing-moves Ψ) Φ ρ _ Φ' δ k = record {}
still-const (nothing-moves Ψ) Φ ρ = record {}
still-same (nothing-moves Ψ) Φ ρ _ = refl
move (nothing-moves Ψ) Φ ρ r c h t x = x
move-shift (nothing-moves Ψ) Φ ρ r c h t x Φ' δ = refl
move-reached (nothing-moves Ψ) Φ ρ r c h t x f e E = never-equal _ _
join (nothing-moves Ψ) Φ ρ O = val (base O) Φ id
join-shift (nothing-moves Ψ) Φ ρ O Φ' δ = never-equal _ _
join-reached (nothing-moves Ψ) Φ ρ O f = never-equal _ _
complete (nothing-moves Ψ) v Φ ρ t P = from-variables v
complete-shift (nothing-moves Ψ) v Φ ρ t P Φ' δ = refl
complete-reached (nothing-moves Ψ) v Φ ρ t P f = never-equal _ _

empty-type : {Γᴹ : Conᴹ Γ} → Tyᴷ Γᴹ zero Empty
empty-type = ty Emptyᶜ (λ Ψ γ x → nothing-moves Ψ) (λ Ψ γ x Φ ρ → refl) (λ Ψ γ x Φ ρ h → refl)
