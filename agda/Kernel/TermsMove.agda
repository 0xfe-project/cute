module Kernel.TermsMove where

open import Equality
open import Syntax.Contexts
open import Terms.TwoUniverses using (Π; lam; app; Σ; pair; part₁; part₂)
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Kan using (Unchanging; transp; unchanging-at)
open import Syntax.Universes
open import Terms.Larger using (larger)
open import Kernel.Heff hiding (Int; each)
open import Kernel.LevelCorrect using (level)
open import Kernel.Worlds
open import Kernel.Meanings
open import Kernel.Syntax hiding (Con; nothing)

-- A term that stands for an entry stands for the moved entry when its variables stand for the moved ones.
at-moved : {σ : Sub Δ Γ} {S : Entries Γ} {n : Nat} {x : Entry Γ} → At S n x → At (seen σ S) n (moved σ x)
at-moved here = here
at-moved (there h) = there (at-moved h)

seen-twice : (σ : Sub Δ Γ) (δ : Sub Θ Δ) (S : Entries Γ) → seen δ (seen σ S) ≡ seen (σ ∘ δ) S
seen-twice σ δ [] = refl
seen-twice σ δ (x ∷ S) = cong₂ _∷_ (moved-twice σ δ x) (seen-twice σ δ S)
  where
  cong₂ : {A B C : Set} (f : A → B → C) {x y : A} {u v : B} → x ≡ y → u ≡ v → f x u ≡ f y v
  cong₂ f refl refl = refl

under-element : (σ : Sub Δ Γ) (A : Ty Γ i) (S : Entries Γ) → seen (σ ↑) (with-element A S) ≡ with-element (A [ σ ]T) (seen σ S)
under-element σ A S = cong (element (A [ σ ∘ p ]T) (q refl) ∷_) (trans (seen-twice p (σ ↑) S) (sym (seen-twice σ p S)))

under-place : (σ : Sub Δ Γ) (S : Entries Γ) → seen (σ ↑I) (with-place S) ≡ with-place (seen σ S)
under-place σ S = cong (place qI ∷_) (trans (seen-twice pI (σ ↑I) S) (sym (seen-twice σ pI S)))

module _ {means : Definitions} {count : Nat} {at : Nat → Nat} where
  term-moves : ∀ {t x} {S : Entries Γ} (σ : Sub Δ Γ) → Term-is means count at S t x → Term-is means count at (seen σ S) t (moved σ x)

  private
    moves-under : {S : Entries Γ} {b : Term} (σ : Sub Δ Γ) (A : Ty Γ i) {x : Entry (Γ ▷ A)} → Term-is means count at (with-element A S) b x → Term-is means count at (with-element (A [ σ ]T) (seen σ S)) b (moved (σ ↑) x)
    moves-under {S = S} {b} σ A {x} h = taken (λ S → Term-is means count at S b (moved (σ ↑) x)) (under-element σ A S) (term-moves (σ ↑) h)

    moves-along : {S : Entries Γ} {b : Term} {x : Entry (Γ ▷I)} (σ : Sub Δ Γ) → Term-is means count at (with-place S) b x → Term-is means count at (with-place (seen σ S)) b (moved (σ ↑I) x)
    moves-along {S = S} {b} {x} σ h = taken (λ S → Term-is means count at S b (moved (σ ↑I) x)) (under-place σ S) (term-moves (σ ↑I) h)

  term-moves σ (var-is h) = var-is (at-moved h)
  term-moves σ (const-is {n} {ks} known b e) = const-is known b (trans (cong (moved σ) e) (moved-twice ε σ (means .entry n (chosen at ks))))
  term-moves σ (univ-is b e) = univ-is b (cong (moved σ) e)
  term-moves σ (pi-is {A = A} {B} {s} a b e) = pi-is {A = A [ σ ]T} {B [ σ ↑ ]T} {s} (term-moves σ a) (moves-under σ A b) (cong (moved σ) e)
  term-moves σ (lam-is {A = A} {B} {s} {t} b e) = lam-is {A = A [ σ ]T} {B [ σ ↑ ]T} {s} {t [ σ ↑ ] refl} (moves-under σ A b) (cong (moved σ) e)
  term-moves σ (app-is {A = A} {B} {s} {t} {a} f u e) = app-is {A = A [ σ ]T} {B [ σ ↑ ]T} {s} {t [ σ ] refl} {a [ σ ] refl} (term-moves σ f) (term-moves σ u) (cong (moved σ) e)
  term-moves σ (sigma-is {A = A} {B} {s} a b e) = sigma-is {A = A [ σ ]T} {B [ σ ↑ ]T} {s} (term-moves σ a) (moves-under σ A b) (cong (moved σ) e)
  term-moves σ (tuple-is {A = A} {B} {s} {t} {u} a b e) = tuple-is {A = A [ σ ]T} {B [ σ ↑ ]T} {s} {t [ σ ] refl} {u [ σ ] refl} (term-moves σ a) (term-moves σ b) (cong (moved σ) e)
  term-moves σ (fst-is {A = A} {B} {s} {t} u e) = fst-is {A = A [ σ ]T} {B [ σ ↑ ]T} {s} {t [ σ ] refl} (term-moves σ u) (cong (moved σ) e)
  term-moves σ (snd-is {A = A} {B} {s} {t} u e) = snd-is {A = A [ σ ]T} {B [ σ ↑ ]T} {s} {t [ σ ] refl} (term-moves σ u) (cong (moved σ) e)
  term-moves σ (path-is {A = A} {s} {t} w a u v e) = path-is {A = A [ σ ↑I ]T} {s [ σ ] refl} {t [ σ ] refl} w (moves-along σ a) (term-moves σ u) (term-moves σ v) (cong (moved σ) e)
  term-moves σ (along-is {A = A} {t} b e) = along-is {A = A [ σ ↑I ]T} {t [ σ ↑I ] refl} (moves-along σ b) (cong (moved σ) e)
  term-moves σ (point-is {A = A} {s} {t} {w} {k} p u v r e) = point-is {A = A [ σ ↑I ]T} {s [ σ ] refl} {t [ σ ] refl} {w [ σ ] refl} {k [ σ ]I} (term-moves σ p) (term-moves σ u) (term-moves σ v) (term-moves σ r) (cong (moved σ) e)
  term-moves σ (transp-is {A = A} {k} {c} {t} w a r u e) = transp-is {A = A [ σ ↑I ]T} {k [ σ ]I} {unchanging-at {A = A} {k} c σ} {t [ σ ] refl} w (moves-along σ a) (term-moves σ r) (term-moves σ u) (cong (moved σ) e)
  term-moves σ (start-is e) = start-is (cong (moved σ) e)
  term-moves σ (finish-is e) = finish-is (cong (moved σ) e)
  term-moves σ (meet-is r s e) = meet-is (term-moves σ r) (term-moves σ s) (cong (moved σ) e)
  term-moves σ (join-is r s e) = join-is (term-moves σ r) (term-moves σ s) (cong (moved σ) e)
  term-moves σ (opposite-is r e) = opposite-is (term-moves σ r) (cong (moved σ) e)
  term-moves σ (let-is {A = A} {t} a u b) = let-is {A = A [ σ ]T} {t [ σ ] refl} (term-moves σ a) (term-moves σ u) (term-moves σ b)
