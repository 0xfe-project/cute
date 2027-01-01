module Kernel.Whole where

open import Equality
open import Fragment.Contexts
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Places
open import Fragment.Universes
open import Fragment.Induction
open import Fragment.Translation using (model)
open import Fragment.Whole
open import Kernel.Heff hiding (Int; each)
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.IntervalCorrect using (cong₂)
open import Kernel.Worlds
open import Kernel.Meanings
import Kernel.WholeMeanings as W
import Syntax.Contexts as S
import Syntax.Paths as S

open Hold model using (over)

-- What a variable or a term stands for in the smaller language, translated into the whole one
whole-entry : Entry Γ → W.Entry (whole-context Γ)
whole-entry nothing = W.nothing
whole-entry (place r) = W.place (whole-int r)
whole-entry (element A t) = W.element (whole-type A) (whole-term t)

whole-entries : Entries Γ → W.Entries (whole-context Γ)
whole-entries = list-map whole-entry

whole-moved : (σ : Sub Δ Γ) (x : Entry Γ) → whole-entry (moved σ x) ≡ W.moved (whole-sub σ) (whole-entry x)
whole-moved σ nothing = refl
whole-moved σ (place r) = refl
whole-moved σ (element A t) = refl

whole-seen : (σ : Sub Δ Γ) (S : Entries Γ) → whole-entries (seen σ S) ≡ W.seen (whole-sub σ) (whole-entries S)
whole-seen σ [] = refl
whole-seen σ (x ∷ S) = cong₂ _∷_ (whole-moved σ x) (whole-seen σ S)

whole-at : {S : Entries Γ} {n : Nat} {x : Entry Γ} → At S n x → W.At (whole-entries S) n (whole-entry x)
whole-at here = W.here
whole-at (there a) = W.there (whole-at a)

whole-element : {x : Entry Γ} → Is-element x → W.Is-element (whole-entry x)
whole-element is-element = W.is-element

whole-below : ∀ {count ls} → All-below count ls → W.All-below count ls
whole-below [] = W.[]
whole-below (b ∷ bs) = b W.∷ whole-below bs

whole-definitions : Definitions → W.Definitions
whole-definitions means .W.entry n at = whole-entry (means .entry n at)

module _ (means : Definitions) where
  whole-known : ∀ {n count} → Known means n count → W.Known (whole-definitions means) n count
  whole-known known .W.an-element at = whole-element (known .an-element at)
  whole-known known .W.fixed h = cong whole-entry (known .fixed h)

  opaque
    unfolding over whole-paths

    -- If a term of the kernel stands for a term of the smaller language, it stands for its translation in the whole one.
    whole-right : ∀ {count at} {S : Entries Γ} {t x} → Term-is means count at S t x → W.Term-is (whole-definitions means) count at (whole-entries S) t (whole-entry x)
    whole-right-with : ∀ {count at} {S : Entries Γ} {A : Ty Γ i} {t x} → Term-is means count at (with-element A S) t x →
      W.Term-is (whole-definitions means) count at (W.with-element (whole-type A) (whole-entries S)) t (whole-entry x)
    whole-right-place : ∀ {count at} {S : Entries Γ} {t x} → Term-is means count at (with-place S) t x →
      W.Term-is (whole-definitions means) count at (W.with-place (whole-entries S)) t (whole-entry x)

    whole-right-with {count = count} {at} {S} {A} {t} {x} h = taken (λ S → W.Term-is (whole-definitions means) count at S t (whole-entry x)) (cong (_ ∷_) (whole-seen p S)) (whole-right h)
    whole-right-place {count = count} {at} {S} {t} {x} h = taken (λ S → W.Term-is (whole-definitions means) count at S t (whole-entry x)) (cong (_ ∷_) (whole-seen pI S)) (whole-right h)

    whole-right (var-is a) = W.var-is (whole-at a)
    whole-right (const-is {n} {ks} known b e) = W.const-is (whole-known known) (whole-below b) (trans (cong whole-entry e) (whole-moved ε (means .entry n (chosen _ ks))))
    whole-right (univ-is b e) = W.univ-is b (cong whole-entry e)
    whole-right (pi-is {A = A} {B} {s} a b e) = W.pi-is {A = whole-type A} {whole-type B} {s} (whole-right a) (whole-right-with b) (cong whole-entry e)
    whole-right (lam-is {A = A} {B} {s} {t} b e) = W.lam-is {A = whole-type A} {whole-type B} {s} {whole-term t} (whole-right-with b) (cong whole-entry e)
    whole-right (app-is {A = A} {B} {s} {t} {a} f u e) = W.app-is {A = whole-type A} {whole-type B} {s} {whole-term t} {whole-term a} (whole-right f) (whole-right u) (cong whole-entry e)
    whole-right (sigma-is {A = A} {B} {s} a b e) = W.sigma-is {A = whole-type A} {whole-type B} {s} (whole-right a) (whole-right-with b) (cong whole-entry e)
    whole-right (tuple-is {A = A} {B} {s} {t} {u} a b e) = W.tuple-is {A = whole-type A} {whole-type B} {s} {whole-term t} {whole-term u} (whole-right a) (whole-right b) (cong whole-entry e)
    whole-right (fst-is {A = A} {B} {s} {t} a e) = W.fst-is {A = whole-type A} {whole-type B} {s} {whole-term t} (whole-right a) (cong whole-entry e)
    whole-right (snd-is {A = A} {B} {s} {t} a e) = W.snd-is {A = whole-type A} {whole-type B} {s} {whole-term t} (whole-right a) (cong whole-entry e)
    whole-right (path-is {A = A} {s} {f} a u v e) = W.path-is {A = whole-type A} {whole-term s} {whole-term f} (whole-right-place a) (whole-right u) (whole-right v) (cong whole-entry e)
    whole-right (along-is {A = A} {t} b e) = W.along-is {A = whole-type A} {whole-term t} (whole-right-place b) (cong whole-entry e)
    whole-right (point-is {A = A} {s} {f} {w} {k} a u v r e) = W.point-is {A = whole-type A} {whole-term s} {whole-term f} {whole-term w} {whole-int k}
      (whole-right a) (whole-right u) (whole-right v) (whole-right r) (cong whole-entry e)
    whole-right (start-is e) = W.start-is (cong whole-entry e)
    whole-right (finish-is e) = W.finish-is (cong whole-entry e)
    whole-right (meet-is {k = k} {l} r s e) = W.meet-is {k = whole-int k} {whole-int l} (whole-right r) (whole-right s) (cong whole-entry e)
    whole-right (join-is {k = k} {l} r s e) = W.join-is {k = whole-int k} {whole-int l} (whole-right r) (whole-right s) (cong whole-entry e)
    whole-right (opposite-is {k = k} r e) = W.opposite-is {k = whole-int k} (whole-right r) (cong whole-entry e)
    whole-right (let-is {A = A} {t} a u b) = W.let-is {A = whole-type A} {whole-term t} (whole-right a) (whole-right u) (whole-right b)
