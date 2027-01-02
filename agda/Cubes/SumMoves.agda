import Cubes.Decisions

module Cubes.SumMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Sums
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Forms
open import Cubes.Parts Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.KanReached Variables using (valued; from-valued; valued-same; valued-moved)
open import Cubes.Partial Variables
open import Cubes.PartialJoins Variables decisions
open import Cubes.PartialCarry Variables decisions
open import Cubes.Sums Variables using (either; Sumᶜ)
open import Cubes.CarriedSums Variables decisions
open import Cubes.JoinedSums Variables decisions

same-sums : ∀ {Ψ} {X X' Y Y' : About Ψ i} → X ≡ X' → Y ≡ Y' → sum-of X Y ≡ sum-of X' Y'
same-sums refl refl = refl

module _ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) where
  module SumLine Φ (ρ : (Φ +) ⇒ Ψ) r c (h : SumStays M N Φ ρ r) = PartialCarry (sum-line M N Φ ρ r c h) (sums-known M N Φ ρ r c h) (sums-known-shift M N Φ ρ r c h)
  module SumJoin Φ (ρ : Φ ⇒ Ψ) = PartialJoins (either L K ∥ ρ) (sums-joined (M ∥ᴷ ρ) (N ∥ᴷ ρ)) (sums-joined-shift (M ∥ᴷ ρ) (N ∥ᴷ ρ))

  sum-moves : Moves (partial (either L K))
  form sum-moves Φ ρ = sums (A [ ρ ]T) (B [ ρ ]T)
  still sum-moves Φ ρ = Both (still M Φ ρ) (still N Φ ρ)
  still-shift sum-moves Φ ρ e Φ' δ k = both (still-shift M Φ ρ (fst e) Φ' δ k) (still-shift N Φ ρ (snd e) Φ' δ k)
  still-const sum-moves Φ ρ = both (still-const M Φ ρ) (still-const N Φ ρ)
  still-same sum-moves Φ ρ e = same-sums (still-same M Φ ρ (fst e)) (still-same N Φ ρ (snd e))
  move sum-moves Φ ρ r c h t x = SumLine.carry-part Φ ρ r c h x
  move-shift sum-moves Φ ρ r c h t x Φ' δ = carry-part-shift (sum-line M N Φ ρ r c h) (sums-known M N Φ ρ r c h) (sums-known-shift M N Φ ρ r c h) δ x
  move-reached sum-moves Φ ρ r c h t x f e E = from-valued {X = Finish (sum-line M N Φ ρ r c h)}
    (trans (sym (valued-same {X = Finish (sum-line M N Φ ρ r c h)} (transp-reached {A = Sum A B [ ρ ]T} {r} {c} {t} {d = refl} f) refl)) (trans (SumLine.carry-part-kept Φ ρ r c h x f) (valued-moved E t x)))
  join sum-moves Φ ρ O = SumJoin.join-part Φ ρ O
  join-shift sum-moves Φ ρ O Φ' δ = join-part-shift (either L K ∥ ρ) (sums-joined (M ∥ᴷ ρ) (N ∥ᴷ ρ)) (sums-joined-shift (M ∥ᴷ ρ) (N ∥ᴷ ρ)) δ O
  join-reached sum-moves Φ ρ O f = SumJoin.join-part-reached Φ ρ O f
  complete sum-moves v Φ ρ t P = completed (partial-completion (either L K)) Φ ρ t P (λ _ → v)
  complete-shift sum-moves v Φ ρ t P Φ' δ = completed-shift (partial-completion (either L K)) Φ ρ t P (λ _ → v) Φ' δ (λ _ → v)
  complete-reached sum-moves v Φ ρ t P f = completed-reached (partial-completion (either L K)) Φ ρ t P (λ _ → v) f

-- Sums of types that move in the same way move in the same way.
same-moving-sums : ∀ {Ψ} {X X' Y Y' : Moving Ψ i} → X ≡ X' → Y ≡ Y' →
  moving (sum-of (about-type X) (about-type Y)) (sum-moves (its-moves X) (its-moves Y)) ≡ moving (sum-of (about-type X') (about-type Y')) (sum-moves (its-moves X') (its-moves Y'))
same-moving-sums refl refl = refl

same-sum-moves : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {M M' : Moves L} {N N' : Moves K} → M ≡ M' → N ≡ N' → sum-moves M N ≡ sum-moves M' N'
same-sum-moves refl refl = refl

sum-type : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} → Tyᴷ Γᴹ i A → Tyᴷ Γᴹ i B → Tyᴷ Γᴹ i (Sum A B)
sum-type Aᴷ Bᴷ = ty (Sumᶜ (raw Aᴷ) (raw Bᴷ)) (λ Ψ γ x → sum-moves (moves Aᴷ Ψ γ x) (moves Bᴷ Ψ γ x))
  (λ Ψ γ x Φ ρ → same-sum-moves (moves-shift Aᴷ Ψ γ x Φ ρ) (moves-shift Bᴷ Ψ γ x Φ ρ))
  (λ Ψ γ x Φ ρ h → same-moving-sums (keeps Aᴷ Ψ γ x Φ ρ (fst h)) (keeps Bᴷ Ψ γ x Φ ρ (snd h)))
