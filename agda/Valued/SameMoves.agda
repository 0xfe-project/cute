import Cubes.Decisions

module Valued.SameMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Cubes.KanArrows Variables using (yo; yo-self; to-yo)
open import Cubes.MovesEqual Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Completed Variables
open import Valued.Cubes Variables
open import Valued.Sides Variables
open import Valued.Operations Variables
open import Valued.Regions Variables
open import Valued.Lines Variables decisions
open import Valued.Kept Variables decisions

still-line-type : (K : Kan (yoᵛ Ψ) i) → ∀ Φ ρ r → (∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → still (movesᵛ K) Φ' (ρ ∘ (δ ↑I))) → Unchangingᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r
still-line-type K Φ ρ r h = same-type-lines K ρ r λ Φ' δ f → still-same-type K Φ' (ρ ∘ (δ ↑I)) (h Φ' δ f)

opaque
  unfolding movesᵛ transpᵛ compᵛ completeᵛ partᵛ meetsᵛ atᵛ onᵛ

  -- The value of a carried element is that of the term that carries it, and the same for composing.
  move-value : (K : Kan (yoᵛ Ψ) i) → ∀ Φ ρ r (c : Unchanging (⌊ type-of K ⌋ᵀ [ ρ ]T) r) h (k : Unchangingᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r) t tᴹ →
    move (movesᵛ K) Φ ρ r c h t tᴹ ≡ atᵛ (type-of K [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ) (transpᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r k (tmᵛ (type-of K [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ) refl)
  move-value {Ψ = Ψ} K Φ ρ r c h k t tᴹ = trans (same-move (moves-shift (Whole-kan.val K) Ψ id (yo-self id) (Φ +) ρ) Φ id r _ _ _ t tᴹ) (same-base (moves (Whole-kan.val K) (Φ +) ρ (yo-self ρ)) Φ id r _ _ t (sym (at-tm {A = type-of K [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ})))

  join-value : (K : Kan (yoᵛ Ψ) i) → ∀ Φ (ρ : Φ ⇒ Ψ) (B : Open (saysᵛ (type-of K) ∥ ρ)) →
    join (movesᵛ K) Φ ρ B ≡ atᵛ (type-of K [ onᵛ ρ ]ᵛᵀ) (compᵛ (K [ onᵛ ρ ]ᴷᵛ) {reached B} {along-sides B} (face-stays B) (sidesᵛ (type-of K [ onᵛ ρ ]ᵛᵀ) (along-sides B) (sides-term B) (all-sides B) refl)
      (baseᵛ (type-of K [ onᵛ ρ ]ᵛᵀ) (base-term B) (base B)) (meetsᵛ (type-of K [ onᵛ ρ ]ᵛᵀ) {reached B} (face-stays B) (all-sides B) (base B) (start-agrees B) (start-meets B)) refl)
  join-value {Ψ = Ψ} K Φ ρ B = same-join (moves-shift (Whole-kan.val K) Ψ id (yo-self id) Φ ρ) Φ id B

  complete-value : (K : Kan (yoᵛ Ψ) i) → ∀ v Φ (ρ : Φ ⇒ Ψ) t (P : Part (saysᵛ (type-of K) ∥ ρ) t) →
    complete (movesᵛ K) v Φ ρ t P ≡ atᵛ (type-of K [ onᵛ ρ ]ᵛᵀ) (completeᵛ v (K [ onᵛ ρ ]ᴷᵛ) (regionᵛ (known-on P)) (partᵛ (type-of K [ onᵛ ρ ]ᵛᵀ) t P refl) refl)
  complete-value {Ψ = Ψ} K v Φ ρ t P = same-complete (moves-shift (Whole-kan.val K) Ψ id (yo-self id) Φ ρ) v Φ id t P

along-is : (A : Tyᵛ (yoᵛ Φ) i) (s t : Tmᵛ (yoᵛ Φ) A) → s ≡ω t → {u : Tm (cube Φ) ⌊ A ⌋ᵀ} (e : ⌊ s ⌋ᵗ ≡ u) (e' : ⌊ t ⌋ᵗ ≡ u) → along A s e ≡ along A t e'
along-is A s t refl e e' = refl

-- Operations are those of a type if it is built in the same way, the same lines stay the same, and carrying and composing give the same terms.
like-type : (K : Kan (yoᵛ Ψ) i) {T : Tyᵛ (yoᵛ Ψ) i} (E : T ≡ω type-of K) (O : Operations T) → (∀ Φ ρ → built O Φ ρ ≡ form (movesᵛ K) Φ ρ) → (∀ Φ ρ → stays O Φ ρ ≡ still (movesᵛ K) Φ ρ) →
  (∀ Φ ρ r h (k : Unchangingᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r) t → carriedᵒ O Φ ρ r h t ≡ω
    transpᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r k (t [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ} (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) (symω E)) (congω (_[ onᵛ {yoᵛ Φ} (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ) E)) →
  (∀ Φ ρ {r s} c u a b b' → joinedᵒ O Φ ρ {r} {s} c u a b ≡ω
    compᵛ (K [ onᵛ ρ ]ᴷᵛ) {r} {s} c (u [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ ▷Iᵛ ▷Fᵛ s} (ρ ∘ pI ∘ pF) ]ᵛᵀ) (symω E)) (a [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ) (symω E)) b' (congω (_[ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ) E)) →
  (∀ v Φ ρ R u → completedᵒ O v Φ ρ R u ≡ω
    completeᵛ v (K [ onᵛ ρ ]ᴷᵛ) R (u [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ ▷Rᵛ R} (ρ ∘ ⌊ pRᵛ {K = R} ⌋ˢ) ]ᵛᵀ) (symω E)) (congω (_[ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ) E)) →
  moving-by O ≡ movingᵛ K
like-type K refl O a s m j c' = cong (moving _) (moves-equal (moves-from O) (movesᵛ K) a s
  (λ Φ ρ r c h h' t tᴹ → trans (along-is (type-of K [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ) _ _ (m Φ ρ r h (still-line-type K Φ ρ r h') (tmᵛ (type-of K [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ)) _ refl) (sym (move-value K Φ ρ r c h' (still-line-type K Φ ρ r h') t tᴹ)))
  (λ Φ ρ B → trans (along-is (type-of K [ onᵛ ρ ]ᵛᵀ) _ _ (j Φ ρ {reached B} {along-sides B} (face-stays B) _ _ _ _) _ refl) (sym (join-value K Φ ρ B)))
  (λ v Φ ρ t P → trans (along-is (type-of K [ onᵛ ρ ]ᵛᵀ) _ _ (c' v Φ ρ (regionᵛ (known-on P)) (partᵛ (type-of K [ onᵛ ρ ]ᵛᵀ) t P refl)) _ refl) (sym (complete-value K v Φ ρ t P))))
