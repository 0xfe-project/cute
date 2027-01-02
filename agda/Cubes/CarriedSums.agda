import Cubes.Decisions

module Cubes.CarriedSums (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Sums
open import Syntax.Kan
open import Syntax.SumOperations
open import Cubes.Base Variables
open import Cubes.Parts Variables
open import Cubes.Kan Variables
open import Cubes.KanReached Variables
open import Cubes.KanTypes Variables using (_∥ᴷ_)
open import Cubes.Partial Variables
open import Cubes.Sums Variables using (Either; from-inl; from-inr; either; either-shift)
open import Cubes.Unchanged Variables decisions
open import Cubes.PartialCarry Variables decisions

spread-shift : ∀ {Ψ} {A : Ty (cube Ψ) i} (L : Local Ψ i A) {t} (x : holds L Ψ id t) Φ (ρ : Φ ⇒ Ψ) → spread L x ∣ᵍ ρ ≡ spread (L ∥ ρ) (shift L Ψ id t x Φ ρ)
spread-shift L x Φ ρ = sym (spread-val (spread L x ∣ᵍ ρ))

-- The type of sums of elements of two types, with what is said about its elements
sum-of : ∀ {Ψ} → About Ψ i → About Ψ i → About Ψ i
sum-of X Y = about (Sum (type X) (type Y)) (partial (either (said X) (said Y)))

at-place : ∀ {Ψ Φ} → About Ψ i → Φ ⇒ Ψ → About Φ i
at-place X ρ = about (type X [ ρ ]T) (said X ∥ ρ)

-- The ends of a line of types that stays the same where r is reached
module _ {Ψ} {A : Ty (cube Ψ) i} {L : Local Ψ i A} (M : Moves L) {Φ} (ρ : (Φ +) ⇒ Ψ) (r : Int (cube Φ)) (h : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → still M Φ' (ρ ∘ (δ ↑I))) where
  lines-same : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → ∀ k → at-place (about A L) (ρ ∘ (δ ,I k)) ≡ at-place (about A L) (ρ ∘ (δ ,I start))
  lines-same Φ' δ f k = cong (λ X → at-place X ⟨ k ⟩I) (still-same M Φ' (ρ ∘ (δ ↑I)) (h Φ' δ f))

  line-unchanging : Unchanging (A [ ρ ]T) r
  line-unchanging = unchanging-on (A [ ρ ]T) r λ Φ' δ f → cong type (still-same M Φ' (ρ ∘ (δ ↑I)) (h Φ' δ f))

-- Both types stay the same along a line.
record Both (P Q : Prop) : Prop where
  constructor both
  field
    fst : P
    snd : Q
open Both public

module _ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) where
  SumStays : ∀ Φ → (ρ : (Φ +) ⇒ Ψ) (r : Int (cube Φ)) → Prop
  SumStays Φ ρ r = ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Both (still M Φ' (ρ ∘ (δ ↑I))) (still N Φ' (ρ ∘ (δ ↑I)))

  sum-line : ∀ Φ (ρ : (Φ +) ⇒ Ψ) r → Unchanging (Sum A B [ ρ ]T) r → SumStays Φ ρ r → Line Φ i
  sum-line Φ ρ r c h = line (Sum A B [ ρ ]T) r c (either L K ∥ (ρ ∘ ⟨ start ⟩I)) (either L K ∥ (ρ ∘ ⟨ finish ⟩I))
    λ Φ' δ f → both-same (sym (lines-same M ρ r (λ Φ' δ f → fst (h Φ' δ f)) Φ' δ f finish)) (sym (lines-same N ρ r (λ Φ' δ f → snd (h Φ' δ f)) Φ' δ f finish))
    where
    both-same : ∀ {Ψ} {X X' Y Y' : About Ψ i} → X ≡ X' → Y ≡ Y' → sum-of X Y ≡ sum-of X' Y'
    both-same refl refl = refl

-- An element of a sum is carried in the type it comes from.
module Left {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) Φ (ρ : (Φ +) ⇒ Ψ) r (c : Unchanging (Sum A B [ ρ ]T) r) (h : SumStays M N Φ ρ r)
  {t : Tm (cube Φ) (A [ ρ ∘ ⟨ start ⟩I ]T)} (g : Good (L ∥ (ρ ∘ ⟨ start ⟩I)) t) where
  private
    W = sum-line M N Φ ρ r c h
    first-still : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → still M Φ' (ρ ∘ (δ ↑I))
    first-still Φ' δ f = fst (h Φ' δ f)
    second-still : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → still N Φ' (ρ ∘ (δ ↑I))
    second-still Φ' δ f = snd (h Φ' δ f)
    stay : Unchanging (A [ ρ ]T) r
    stay = line-unchanging M ρ r first-still

  left-moved : holds L Φ (ρ ∘ ⟨ finish ⟩I) (transp (A [ ρ ]T) r stay t refl)
  left-moved = move M Φ ρ r stay first-still t (val g Φ id)

  left-value : Partly (at-finish W) (carried W (inl t refl))
  left-value = renamed (partial (at-finish W)) {id} (sym (transp-inl (A [ ρ ]T) (B [ ρ ]T) r c stay t)) (known-value (from-inl (spread (L ∥ (ρ ∘ ⟨ finish ⟩I)) left-moved)))

  left-moved-shift : ∀ Φ' (δ : Φ' ⇒ Φ) → shift L Φ (ρ ∘ ⟨ finish ⟩I) _ left-moved Φ' δ ≡
    move M Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) (unchanging-at {A = A [ ρ ]T} stay δ) (λ Φ'' δ' f → first-still Φ'' (δ ∘ δ') f) (t [ δ ] refl) (val g Φ' δ)
  left-moved-shift Φ' δ = trans (move-shift M Φ ρ r stay first-still t (val g Φ id) Φ' δ) (cong (move M Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) _ _ (t [ δ ] refl)) (val-shift g Φ id Φ' δ))

  left-good-shift : ∀ Φ' (δ : Φ' ⇒ Φ) → spread (L ∥ (ρ ∘ ⟨ finish ⟩I)) left-moved ∣ᵍ δ ≡
    spread (L ∥ (ρ ∘ (δ ,I finish))) (move M Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) (unchanging-at {A = A [ ρ ]T} stay δ) (λ Φ'' δ' f → first-still Φ'' (δ ∘ δ') f) (t [ δ ] refl) (val g Φ' δ))
  left-good-shift Φ' δ = trans (spread-shift (L ∥ (ρ ∘ ⟨ finish ⟩I)) left-moved Φ' δ) (cong (spread (L ∥ (ρ ∘ (δ ,I finish)))) (left-moved-shift Φ' δ))

  left-value-shift : ∀ Φ' (δ : Φ' ⇒ Φ) → partly-shift left-value Φ' δ ≡ renamed (partial (at-finish W ∥ δ)) {id} (cong (λ v → v [ δ ] refl) (sym (transp-inl (A [ ρ ]T) (B [ ρ ]T) r c stay t)))
    (known-value (from-inl (spread (L ∥ (ρ ∘ (δ ,I finish))) (move M Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) (unchanging-at {A = A [ ρ ]T} stay δ) (λ Φ'' δ' f → first-still Φ'' (δ ∘ δ') f) (t [ δ ] refl) (val g Φ' δ)))))
  left-value-shift Φ' δ = trans (renamed-shift (partial (at-finish W)) {id} (sym (transp-inl (A [ ρ ]T) (B [ ρ ]T) r c stay t)) (known-value (from-inl (spread (L ∥ (ρ ∘ ⟨ finish ⟩I)) left-moved))) Φ' δ)
    (cong (λ x → renamed (partial (at-finish W ∥ δ)) {id} (cong (λ v → v [ δ ] refl) (sym (transp-inl (A [ ρ ]T) (B [ ρ ]T) r c stay t))) (known-value (from-inl x))) (left-good-shift Φ' δ))

  left-kept : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Kept (W ∣ˡ δ) (inl (t [ δ ] refl) refl) (known-value (from-inl (g ∣ᵍ δ))) (partly-shift left-value Φ' δ)
  left-kept Φ' δ f = trans (cong (valued (Finish (W ∣ˡ δ)) _) (left-value-shift Φ' δ))
      (trans (sym (valued-same {X = Finish (W ∣ˡ δ)} (cong (λ v → v [ δ ] refl) (sym (transp-inl (A [ ρ ]T) (B [ ρ ]T) r c stay t))) refl))
      (trans (from-left (move-valued M Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) _ _ (t [ δ ] refl) (val g Φ' δ) f (sym (lines-same M ρ r first-still Φ' δ f finish))) (lines-same N ρ r second-still Φ' δ f finish))
        (cong (λ x → valued (Start (W ∣ˡ δ)) (inl (t [ δ ] refl) refl) (known-value (from-inl x))) (spread-val (g ∣ᵍ δ)))))
    where
    from-left : ∀ {Ψ} {V V' : Valued Ψ i} {Y Y' : About Ψ i} → V ≡ V' → Y ≡ Y' →
      valued (sum-of (kind V) Y) (inl (element V) refl) (known-value (from-inl (spread (said (kind V)) (worth V)))) ≡ valued (sum-of (kind V') Y') (inl (element V') refl) (known-value (from-inl (spread (said (kind V')) (worth V'))))
    from-left refl refl = refl

  left-carried : Carried W (inl t refl) (known-good (at-start W) (spread (at-start W) (from-inl g)))
  left-carried = carried-to left-value left-kept

-- The same for the second type
module Right {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) Φ (ρ : (Φ +) ⇒ Ψ) r (c : Unchanging (Sum A B [ ρ ]T) r) (h : SumStays M N Φ ρ r)
  {t : Tm (cube Φ) (B [ ρ ∘ ⟨ start ⟩I ]T)} (g : Good (K ∥ (ρ ∘ ⟨ start ⟩I)) t) where
  private
    W = sum-line M N Φ ρ r c h
    first-still : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → still N Φ' (ρ ∘ (δ ↑I))
    first-still Φ' δ f = snd (h Φ' δ f)
    second-still : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → still M Φ' (ρ ∘ (δ ↑I))
    second-still Φ' δ f = fst (h Φ' δ f)
    stay : Unchanging (B [ ρ ]T) r
    stay = line-unchanging N ρ r first-still

  right-moved : holds K Φ (ρ ∘ ⟨ finish ⟩I) (transp (B [ ρ ]T) r stay t refl)
  right-moved = move N Φ ρ r stay first-still t (val g Φ id)

  right-value : Partly (at-finish W) (carried W (inr t refl))
  right-value = renamed (partial (at-finish W)) {id} (sym (transp-inr (A [ ρ ]T) (B [ ρ ]T) r c stay t)) (known-value (from-inr (spread (K ∥ (ρ ∘ ⟨ finish ⟩I)) right-moved)))

  right-moved-shift : ∀ Φ' (δ : Φ' ⇒ Φ) → shift K Φ (ρ ∘ ⟨ finish ⟩I) _ right-moved Φ' δ ≡
    move N Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) (unchanging-at {A = B [ ρ ]T} stay δ) (λ Φ'' δ' f → first-still Φ'' (δ ∘ δ') f) (t [ δ ] refl) (val g Φ' δ)
  right-moved-shift Φ' δ = trans (move-shift N Φ ρ r stay first-still t (val g Φ id) Φ' δ) (cong (move N Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) _ _ (t [ δ ] refl)) (val-shift g Φ id Φ' δ))

  right-good-shift : ∀ Φ' (δ : Φ' ⇒ Φ) → spread (K ∥ (ρ ∘ ⟨ finish ⟩I)) right-moved ∣ᵍ δ ≡
    spread (K ∥ (ρ ∘ (δ ,I finish))) (move N Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) (unchanging-at {A = B [ ρ ]T} stay δ) (λ Φ'' δ' f → first-still Φ'' (δ ∘ δ') f) (t [ δ ] refl) (val g Φ' δ))
  right-good-shift Φ' δ = trans (spread-shift (K ∥ (ρ ∘ ⟨ finish ⟩I)) right-moved Φ' δ) (cong (spread (K ∥ (ρ ∘ (δ ,I finish)))) (right-moved-shift Φ' δ))

  right-value-shift : ∀ Φ' (δ : Φ' ⇒ Φ) → partly-shift right-value Φ' δ ≡ renamed (partial (at-finish W ∥ δ)) {id} (cong (λ v → v [ δ ] refl) (sym (transp-inr (A [ ρ ]T) (B [ ρ ]T) r c stay t)))
    (known-value (from-inr (spread (K ∥ (ρ ∘ (δ ,I finish))) (move N Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) (unchanging-at {A = B [ ρ ]T} stay δ) (λ Φ'' δ' f → first-still Φ'' (δ ∘ δ') f) (t [ δ ] refl) (val g Φ' δ)))))
  right-value-shift Φ' δ = trans (renamed-shift (partial (at-finish W)) {id} (sym (transp-inr (A [ ρ ]T) (B [ ρ ]T) r c stay t)) (known-value (from-inr (spread (K ∥ (ρ ∘ ⟨ finish ⟩I)) right-moved))) Φ' δ)
    (cong (λ x → renamed (partial (at-finish W ∥ δ)) {id} (cong (λ v → v [ δ ] refl) (sym (transp-inr (A [ ρ ]T) (B [ ρ ]T) r c stay t))) (known-value (from-inr x))) (right-good-shift Φ' δ))

  right-kept : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Kept (W ∣ˡ δ) (inr (t [ δ ] refl) refl) (known-value (from-inr (g ∣ᵍ δ))) (partly-shift right-value Φ' δ)
  right-kept Φ' δ f = trans (cong (valued (Finish (W ∣ˡ δ)) _) (right-value-shift Φ' δ))
      (trans (sym (valued-same {X = Finish (W ∣ˡ δ)} (cong (λ v → v [ δ ] refl) (sym (transp-inr (A [ ρ ]T) (B [ ρ ]T) r c stay t))) refl))
      (trans (from-right (move-valued N Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) _ _ (t [ δ ] refl) (val g Φ' δ) f (sym (lines-same N ρ r first-still Φ' δ f finish))) (lines-same M ρ r second-still Φ' δ f finish))
        (cong (λ x → valued (Start (W ∣ˡ δ)) (inr (t [ δ ] refl) refl) (known-value (from-inr x))) (spread-val (g ∣ᵍ δ)))))
    where
    from-right : ∀ {Ψ} {V V' : Valued Ψ i} {Y Y' : About Ψ i} → V ≡ V' → Y ≡ Y' →
      valued (sum-of Y (kind V)) (inr (element V) refl) (known-value (from-inr (spread (said (kind V)) (worth V)))) ≡ valued (sum-of Y' (kind V')) (inr (element V') refl) (known-value (from-inr (spread (said (kind V')) (worth V'))))
    from-right refl refl = refl

  right-carried : Carried W (inr t refl) (known-good (at-start W) (spread (at-start W) (from-inr g)))
  right-carried = carried-to right-value right-kept

module _ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) where
  known-carried : ∀ Φ (ρ : (Φ +) ⇒ Ψ) r c h {t} (x : Either (L ∥ (ρ ∘ ⟨ start ⟩I)) (K ∥ (ρ ∘ ⟨ start ⟩I)) t) → let W = sum-line M N Φ ρ r c h in Carried W t (known-good (at-start W) (spread (at-start W) x))
  known-carried Φ ρ r c h (from-inl g) = Left.left-carried M N Φ ρ r c h g
  known-carried Φ ρ r c h (from-inr g) = Right.right-carried M N Φ ρ r c h g

module _ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} (M : Moves L) (N : Moves K) where
  module _ Φ (ρ : (Φ +) ⇒ Ψ) r (c : Unchanging (Sum A B [ ρ ]T) r) (h : SumStays M N Φ ρ r) where
    private
      W = sum-line M N Φ ρ r c h

    sums-known : CarriedKnown W
    sums-known Φ' δ x = known-carried (M ∥ᴷ (ρ ∘ (δ ↑I))) (N ∥ᴷ (ρ ∘ (δ ↑I))) Φ' id (r [ δ ]I) (unchanging-at {A = Sum A B [ ρ ]T} c δ) (λ Φ'' δ' f → h Φ'' (δ ∘ δ') f) x

    sums-known-shift : CarriedKnownShift W sums-known
    sums-known-shift Φ₁ ε (from-inl g) Φ' δ = Left.left-value-shift (M ∥ᴷ (ρ ∘ (ε ↑I))) (N ∥ᴷ (ρ ∘ (ε ↑I))) Φ₁ id (r [ ε ]I) (unchanging-at {A = Sum A B [ ρ ]T} c ε) (λ Φ'' δ' f → h Φ'' (ε ∘ δ') f) g Φ' δ
    sums-known-shift Φ₁ ε (from-inr g) Φ' δ = Right.right-value-shift (M ∥ᴷ (ρ ∘ (ε ↑I))) (N ∥ᴷ (ρ ∘ (ε ↑I))) Φ₁ id (r [ ε ]I) (unchanging-at {A = Sum A B [ ρ ]T} c ε) (λ Φ'' δ' f → h Φ'' (ε ∘ δ') f) g Φ' δ
