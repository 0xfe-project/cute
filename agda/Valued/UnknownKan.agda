import Cubes.Decisions

module Valued.UnknownKan (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.LineRegions Variables decisions
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Completed Variables
open import Valued.Cubes Variables
open import Valued.CubeLines Variables
open import Valued.Operations Variables
open import Valued.Packing Variables
open import Valued.Packed Variables decisions
open import Valued.Kept Variables decisions
open import Valued.Points Variables decisions
open import Valued.SameMoves Variables decisions
open import Valued.Restrict Variables decisions
open import Valued.StayingLines Variables decisions
open import Valued.PartlyKnown Variables
open import Valued.UnknownTerms Variables
open import Valued.UnknownOperations Variables decisions hiding (completed-reached)
open import Valued.UnknownLine Variables decisions
open import Valued.UnknownMoves Variables decisions

from-known : (Q : Partlyᵛ Γᵛ i) (w : Everywhere (where-known Q)) {x : Tmᵛ Γᵛ (Unknownᵛ Q)} {y : Tmᵛ Γᵛ (type-of (known-of Q w))} → x [ idᵛ ]ᵛ symω (Unknown-reachedᵛ Q w) ≡ω y → x ≡ω y [ idᵛ ]ᵛ Unknown-reachedᵛ Q w
from-known Q w refl = refl

-- Where the type is known, a composition is one in the known type.
module _ {Γ : Conᵛ} {i : Nat} (Q : Partlyᵛ Γ i) (w : Everywhere (where-known Q)) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Unknownᵛ Q [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Unknownᵛ Q))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  private
    module J = Join-unknown Q {r} {s} c u a b
    onto : Subᵛ Γ (Γ ▷Rᵛ where-known Q)
    onto = _,Rᵛ_ {K = where-known Q} idᵛ w

  sides-known : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of (known-of Q w) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)
  sides-known = u [ idᵛ ]ᵛ congω (_[ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) (symω (Unknown-reachedᵛ Q w))

  base-known : Tmᵛ Γ (type-of (known-of Q w))
  base-known = a [ idᵛ ]ᵛ symω (Unknown-reachedᵛ Q w)

  sides-same : J.sides-there [ _↑Fᵛ {r = s} (onto ↑Iᵛ) ]ᵛ refl ≡ω sides-known
  sides-same = in-place {s = s} {A = Unknownᵛ Q [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u on-face _ (congω (_[ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) (symω (Unknown-reachedᵛ Q w)))

  base-same : J.base-there [ onto ]ᵛ refl ≡ω base-known
  base-same = refl

  same-comp : ∀ {u' a'} → J.sides-there [ _↑Fᵛ {r = s} (onto ↑Iᵛ) ]ᵛ refl ≡ω u' → J.base-there [ onto ]ᵛ refl ≡ω a' → (b' : a' [ pFᵛ {r = r} ]ᵛ refl ≡ω u' [ sides-startᵛ {r = r} {s} c ]ᵛ refl) →
    compᵛ (known-there Q) {r} {s} c J.sides-there J.base-there J.meet-there refl [ onto ]ᵛ refl ≡ω compᵛ (known-of Q w) {r} {s} c u' a' b' refl
  same-comp refl refl b' = refl

  joined-known : (b' : base-known [ pFᵛ {r = r} ]ᵛ refl ≡ω sides-known [ sides-startᵛ {r = r} {s} c ]ᵛ refl) → J.joined ≡ω compᵛ (known-of Q w) {r} {s} c sides-known base-known b' (Unknown-reachedᵛ Q w)
  joined-known b' = from-known Q w (transω (J.joined-there w) (same-comp sides-same base-same b'))

-- The same for an element that is known in a region
module _ {Γ : Conᵛ} {i : Nat} (Q : Partlyᵛ Γ i) (w : Everywhere (where-known Q)) (v : Variables) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Unknownᵛ (Q [ pRᵛ {K = K} ]ᴾᵛ))) where
  private
    module C = Complete-unknown v Q K u

  value-known : Tmᵛ (Γ ▷Rᵛ K) (type-of (known-of Q w) [ pRᵛ {K = K} ]ᵛᵀ)
  value-known = u [ idᵛ ]ᵛ congω (_[ pRᵛ {K = K} ]ᵛᵀ) (symω (Unknown-reachedᵛ Q w))

  completed-in-known : C.completed ≡ω completeᵛ v (known-of Q w) K value-known (Unknown-reachedᵛ Q w)
  completed-in-known = from-known Q w (C.completed-there w)

-- Where the type is known, the operations are those of the known type.
module _ {Ψ : Cube} {i : Nat} (P : Partlyᵛ (yoᵛ Ψ) i) (f : Everywhere (where-known P)) where
  private
    K : Kan (yoᵛ Ψ) i
    K = known-of P f

    there-at : ∀ {Φ} (ρ : Φ ⇒ Ψ) → Known-at (P [ onᵛ ρ ]ᴾᵛ)
    there-at ρ = at-cube P f (onᵛ ρ)

    same-stays : ∀ Φ ρ (d : Known? (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ)) → Stayᵖ (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ) d ≡ still (movesᵛ K) Φ ρ
    same-stays Φ ρ (it-is w) = cong (λ M → still M Φ id) (sym (moves-∥ K ρ))
    same-stays Φ ρ (it-is-not n) = nothing (n (there-at ρ))

    same-form : ∀ Φ ρ (d : Known? (P [ onᵛ {yoᵛ Φ} ρ ]ᴾᵛ)) → Builtᵖ (P [ onᵛ {yoᵛ Φ} ρ ]ᴾᵛ) d ≡ form (movesᵛ K) Φ ρ
    same-form Φ ρ (it-is w) = cong (λ M → form M Φ id) (sym (moves-∥ K ρ))
    same-form Φ ρ (it-is-not n) = nothing (n (there-at ρ))

    E : Unknownᵛ P ≡ω type-of K
    E = Unknown-reachedᵛ P f

    carried-there : ∀ Φ ρ r h (k : Unchangingᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r) t → carriedᵒ (unknown-operations P) Φ ρ r h t ≡ω
      transpᵛ (K [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r k (t [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ} (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) (symω E)) (congω (_[ onᵛ {yoᵛ Φ} (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ) E)
    carried-there Φ ρ r h k t = Carry-unknown.carried-along (P [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴾᵛ) r (line-unchanging P Φ ρ r h) t
      (always-everywhere {K = where-known P [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴿ} (everywhere-at {K = where-known P} f (onᵛ {yoᵛ Φ ▷Iᵛ} ρ)))

    joined-there : ∀ Φ ρ {r s} c u a b b' → joinedᵒ (unknown-operations P) Φ ρ {r} {s} c u a b ≡ω
      compᵛ (K [ onᵛ ρ ]ᴷᵛ) {r} {s} c (u [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ ▷Iᵛ ▷Fᵛ s} (ρ ∘ pI ∘ pF) ]ᵛᵀ) (symω E)) (a [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ) (symω E)) b' (congω (_[ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ) E)
    joined-there Φ ρ {r} {s} c u a b b' = joined-known (P [ onᵛ ρ ]ᴾᵛ) (everywhere-at {K = where-known P} f (onᵛ ρ)) {r} {s} c u a b b'

    completed-known : ∀ v Φ ρ R u → completedᵒ (unknown-operations P) v Φ ρ R u ≡ω
      completeᵛ v (K [ onᵛ ρ ]ᴷᵛ) R (u [ idᵛ ]ᵛ congω (_[ onᵛ {yoᵛ Φ ▷Rᵛ R} (ρ ∘ ⌊ pRᵛ {K = R} ⌋ˢ) ]ᵛᵀ) (symω E)) (congω (_[ onᵛ {yoᵛ Φ} ρ ]ᵛᵀ) E)
    completed-known v Φ ρ R u = completed-in-known (P [ onᵛ ρ ]ᴾᵛ) (everywhere-at {K = where-known P} f (onᵛ ρ)) v R u

  reached-moving : moving-by (unknown-operations P) ≡ movingᵛ K
  reached-moving = like-type K E (unknown-operations P) (λ Φ ρ → same-form Φ ρ (whether _)) (λ Φ ρ → same-stays Φ ρ (whether _)) carried-there joined-there completed-known

-- The type over a cube, with its operations, known by its laws
opaque
  movingᵖ : (P : Partlyᵛ (yoᵛ Ψ) i) → Moving Ψ i
  movingᵖ P = moving-by (unknown-operations P)

  movingᵖ-is : (P : Partlyᵛ (yoᵛ Ψ) i) → movingᵖ P ≡ moving-by (unknown-operations P)
  movingᵖ-is P = refl

  movingᵖ-∥ : (P : Partlyᵛ (yoᵛ Ψ) i) (ρ : Φ ⇒ Ψ) → restrict (movingᵖ P) ρ ≡ movingᵖ (P [ onᵛ ρ ]ᴾᵛ)
  movingᵖ-∥ P ρ = refl

movingᵖ-reached : (P : Partlyᵛ (yoᵛ Ψ) i) (f : Everywhere (where-known P)) → movingᵖ P ≡ movingᵛ (known-of P f)
movingᵖ-reached P f = trans (movingᵖ-is P) (reached-moving P f)

-- A line of partly known types that stays the same has the same operations as its start.
line-keeps : (h : Partlyᵛ (yoᵛ (Φ +)) i) (d : Known? h) → Stayᵖ h d → movingᵖ h ≡ movingᵖ (h [ onᵛ at-start ]ᴾᵛ)
line-keeps h (it-is-not n) s = same-partly s
  where
  same-partly : ∀ {Ψ i} {P Q : Partlyᵛ (yoᵛ Ψ) i} → P ≡ω Q → movingᵖ P ≡ movingᵖ Q
  same-partly refl = refl
line-keeps {Φ = Φ} h (it-is w) s = trans (movingᵖ-reached h (everywhere {K = where-known h} w)) (trans (same-types-move (knowns-same (kept-stay h (it-is w) s) (everywhere {K = where-known h} w) (still-inside h w at-start)))
  (sym (movingᵖ-reached (h [ onᵛ at-start ]ᴾᵛ) (still-inside h w at-start))))

keeps-of-moving : (P : Partlyᵛ (yoᵛ Ψ) i) → ∀ Φ ρ → Stays-at P Φ ρ → restrict (movingᵖ P) ρ ≡ restrict (restrict (movingᵖ P) ρ) at-start
keeps-of-moving P Φ ρ s = trans (movingᵖ-∥ P ρ) (trans (line-keeps (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ) (whether _) s)
  (trans (sym (movingᵖ-∥ (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ) at-start)) (sym (cong (λ M → restrict M at-start) (movingᵖ-∥ P ρ)))))

opaque
  unfolding movingᵖ

  unknown-keeps : (P : Partlyᵛ (yoᵛ Ψ) i) → Keeps (moves-from (unknown-operations P))
  unknown-keeps P Φ ρ s = keeps-of-moving P Φ ρ s

opaque
  unknown-moves : (P : Partlyᵛ (yoᵛ Ψ) i) → Moves (saysᵛ (Unknownᵛ P))
  unknown-moves P = moves-from (unknown-operations P)

  unknown-moves-is : (P : Partlyᵛ (yoᵛ Ψ) i) → unknown-moves P ≡ moves-from (unknown-operations P)
  unknown-moves-is P = refl

  unknown-moves-∥ : (P : Partlyᵛ (yoᵛ Ψ) i) (ρ : Φ ⇒ Ψ) → unknown-moves P ∥ᴷ ρ ≡ unknown-moves (P [ onᵛ ρ ]ᴾᵛ)
  unknown-moves-∥ P ρ = refl

  unknown-moves-keep : (P : Partlyᵛ (yoᵛ Ψ) i) → Keeps (unknown-moves P)
  unknown-moves-keep P = unknown-keeps P

unknown-packed : Partlyᵛ Γᵛ i → Packed Γᵛ i
unknown-packed P = packed (Unknownᵛ P) (λ Ψ σ → unknown-moves (P [ σ ]ᴾᵛ)) (λ Ψ σ Φ ρ → unknown-moves-∥ (P [ σ ]ᴾᵛ) ρ) (λ Ψ σ → unknown-moves-keep (P [ σ ]ᴾᵛ))

-- The type that is known only in a region, with its operations
opaque
  Unknownᴷ : Partlyᵛ Γᵛ i → Kan Γᵛ i
  Unknownᴷ P = pack (unknown-packed P)

  Unknownᴷ-is : (P : Partlyᵛ Γᵛ i) → Unknownᴷ P ≡ω pack (unknown-packed P)
  Unknownᴷ-is P = refl

  Unknownᴷ-type : {P : Partlyᵛ Γᵛ i} → type-of (Unknownᴷ P) ≡ω Unknownᵛ P
  Unknownᴷ-type = refl

  Unknownᴷ-moved : (P : Partlyᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → Unknownᴷ P [ σ ]ᴷᵛ ≡ω Unknownᴷ (P [ σ ]ᴾᵛ)
  Unknownᴷ-moved P σ = refl
{-# REWRITE Unknownᴷ-type #-}

Unknownᴷ-over : (P : Partlyᵛ (yoᵛ Ψ) i) → movingᵛ (Unknownᴷ P) ≡ moving-by (unknown-operations P)
Unknownᴷ-over P = trans (same-types-move (Unknownᴷ-is P)) (cong (moving _) (trans (moves-pack (unknown-packed P)) (unknown-moves-is P)))

-- Where the type is known, it is the known type, with the same operations.
Unknownᴷ-reached : (P : Partlyᵛ Γᵛ i) (f : Everywhere (where-known P)) → Unknownᴷ P ≡ω known-of P f
Unknownᴷ-reached P f = kans-equal refl λ Ψ γ x → transω (Unknownᴷ-moved P (fromᵛ x)) (reached-there (P [ fromᵛ x ]ᴾᵛ) (everywhere-at {K = where-known P} f (fromᵛ x)))
  where
  reached-there : ∀ {Ψ} (P : Partlyᵛ (yoᵛ Ψ) _) (f : Everywhere (where-known P)) → Unknownᴷ P ≡ω known-of P f
  reached-there P f = moving-equal (trans (Unknownᴷ-over P) (reached-moving P f))
