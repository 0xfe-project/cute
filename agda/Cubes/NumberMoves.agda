import Cubes.Decisions

module Cubes.NumberMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Kan
open import Syntax.NumberOperations
open import Cubes.Base Variables
open import Cubes.Forms
open import Cubes.Parts Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.Recursion Variables
open import Cubes.Numbers Variables using (ℕᶜ)
open import Cubes.KanNumbers Variables decisions

-- Every line of a type that depends on nothing stays the same.
record Always : Prop where

same-number : ∀ {Ψ} (E : about ℕ (Numbers-over Ψ) ≡ about ℕ (Numbers-over Ψ)) (t : Tm (cube Ψ) ℕ) (x : Number Ψ t) → x ≡ moved-to E t x
same-number refl t x = refl

-- Nothing happens to numbers along lines.
number-moves : ∀ Ψ → Moves (Numbers-over Ψ)
form (number-moves Ψ) Φ ρ = numbers
still (number-moves Ψ) Φ ρ = Always
still-shift (number-moves Ψ) Φ ρ _ Φ' δ k = record {}
still-const (number-moves Ψ) Φ ρ = record {}
still-same (number-moves Ψ) Φ ρ _ = refl
move (number-moves Ψ) Φ ρ r c h t x = renamed (Numbers-over Φ) {id} (sym (transp-ℕ r c t refl)) x
move-shift (number-moves Ψ) Φ ρ r c h t x Φ' δ = renamed-shift (Numbers-over Φ) {id} (sym (transp-ℕ r c t refl)) x Φ' δ
move-reached (number-moves Ψ) Φ ρ r c h t x f e E = trans (renamed-twice (Numbers-over Φ) {id} (sym (transp-ℕ r c t refl)) _ x) (same-number E t x)
join (number-moves Ψ) Φ ρ O = join-numbers {Φ} O
join-shift (number-moves Ψ) Φ ρ O Φ' δ = join-numbers-shift {Φ} O Φ' δ
join-reached (number-moves Ψ) Φ ρ O f = join-numbers-reached {Φ} O f
complete (number-moves Ψ) v Φ ρ t P = completed (numbers-completion Ψ) Φ ρ t P (λ _ → v)
complete-shift (number-moves Ψ) v Φ ρ t P Φ' δ = completed-shift (numbers-completion Ψ) Φ ρ t P (λ _ → v) Φ' δ (λ _ → v)
complete-reached (number-moves Ψ) v Φ ρ t P f = completed-reached (numbers-completion Ψ) Φ ρ t P (λ _ → v) f

number-type : {Γᴹ : Conᴹ Γ} → Tyᴷ Γᴹ zero ℕ
number-type = ty ℕᶜ (λ Ψ γ x → number-moves Ψ) (λ Ψ γ x Φ ρ → refl) (λ Ψ γ x Φ ρ h → refl)
