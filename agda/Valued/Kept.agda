import Cubes.Decisions

module Valued.Kept (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.KanUniverse Variables
open import Cubes.KanArrows Variables using (yo; yo-self; to-yo)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.Covering Variables decisions
open import Valued.Points Variables decisions
open import Valued.Lines Variables decisions

-- How the elements of a type over a cube move
opaque
  unfolding saysᵛ _[_]ᴷᵛ

  movesᵛ : (A : Kan (yoᵛ Ψ) i) → Moves (saysᵛ (type-of A))
  movesᵛ {Ψ = Ψ} A = moves (Whole-kan.val A) Ψ id (yo-self id)

  moves-∥ : (A : Kan (yoᵛ Ψ) i) (ρ : Φ ⇒ Ψ) → movesᵛ A ∥ᴷ ρ ≡ movesᵛ (A [ onᵛ ρ ]ᴷᵛ)
  moves-∥ {Ψ = Ψ} A ρ = moves-shift (Whole-kan.val A) Ψ id (yo-self id) _ ρ

  keepsᵛ : (A : Kan (yoᵛ Ψ) i) → Keeps (movesᵛ A)
  keepsᵛ {Ψ = Ψ} A = keeps (Whole-kan.val A) Ψ id (yo-self id)

movingᵛ : Kan (yoᵛ Ψ) i → Moving Ψ i
movingᵛ A = moving (about ⌊ type-of A ⌋ᵀ (saysᵛ (type-of A))) (movesᵛ A)

opaque
  unfolding movesᵛ fromᵛ

  -- Types over a cube are equal if their elements are the same and move in the same way.
  moving-equal : {A B : Kan (yoᵛ Ψ) i} → movingᵛ A ≡ movingᵛ B → A ≡ω B
  moving-equal {Ψ = Ψ} {i = i} {A} {B} e = kan-whole (types-equal (Whole-kan.val A) (Whole-kan.val B) (cong (λ M → type (about-type M)) e)
    λ Φ γ x → trans (sym (known-of A γ)) (trans (known-same e (λ Φ' δ → keepsᵛ A Φ' (γ ∘ δ)) (λ Φ' δ → keepsᵛ B Φ' (γ ∘ δ))) (known-of B γ)))
    where
    restricted : ∀ {Φ} (M : Moving Ψ i) (γ : Φ ⇒ Ψ) → Keeps (its-moves M ∥ᴷ γ) → Known-type Φ i
    restricted (moving (about T L) M) γ k = known-type (T [ γ ]T) (whole-type (L ∥ γ) (M ∥ᴷ γ) k)
    known-same : ∀ {Φ} {γ : Φ ⇒ Ψ} {M N : Moving Ψ i} → M ≡ N → (k : Keeps (its-moves M ∥ᴷ γ)) (k' : Keeps (its-moves N ∥ᴷ γ)) → restricted M γ k ≡ restricted N γ k'
    known-same refl k k' = refl
    known-of : ∀ {Φ} (A : Kan (yoᵛ Ψ) i) (γ : Φ ⇒ Ψ) → restricted (movingᵛ A) γ (λ Φ' δ → keepsᵛ A Φ' (γ ∘ δ)) ≡ known-type (⌊ type-of A ⌋ᵀ [ γ ]T) (whole-type _ (moves (Whole-kan.val A) Φ γ (yo-self γ)) (keeps (Whole-kan.val A) Φ γ (yo-self γ)))
    known-of A γ = cong (known-type _) (same-whole _ _ (moves-shift (Whole-kan.val A) Ψ id (yo-self id) _ γ))

moving-∥ : (A : Kan (yoᵛ Ψ) i) (ρ : Φ ⇒ Ψ) → moving (about (⌊ type-of A ⌋ᵀ [ ρ ]T) (saysᵛ (type-of A) ∥ ρ)) (movesᵛ A ∥ᴷ ρ) ≡ movingᵛ (A [ onᵛ ρ ]ᴷᵛ)
moving-∥ A ρ = cong (moving (about (⌊ type-of A ⌋ᵀ [ ρ ]T) (saysᵛ (type-of A) ∥ ρ))) (moves-∥ A ρ)

-- A line of types that stays the same is equal to its start.
still-same-type : (A : Kan (yoᵛ Ψ) i) → ∀ Φ ρ → still (movesᵛ A) Φ ρ → Same-typeᵛ A Φ ρ
still-same-type A Φ ρ h = moving-equal (trans (sym (moving-∥ A ρ)) (trans (keepsᵛ A Φ ρ h) (moving-∥ A (ρ ∘ ⟨ start ⟩I ∘ pI))))

-- A line of types that is equal to its start stays the same.
same-type-still : (A : Kan (yoᵛ Ψ) i) → ∀ Φ ρ → Same-typeᵛ A Φ ρ → still (movesᵛ A) Φ ρ
same-type-still A Φ ρ e = still-along (sym (moves-∥ A ρ)) id (carried (symω e) (still-along (moves-∥ A (ρ ∘ ⟨ start ⟩I ∘ pI)) id (still-const (movesᵛ A) Φ (ρ ∘ ⟨ start ⟩I))))
  where
  carried : {B C : Kan (yoᵛ (Φ +)) _} → B ≡ω C → still (movesᵛ B) Φ id → still (movesᵛ C) Φ id
  carried refl s = s
