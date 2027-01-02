module Syntax.MarkedOperations where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Marked
open import Syntax.Kan

private variable
  m : Nat

unmarked : {A : Ty Γ i} → Tm Γ (Marked m A) → Tm Γ A
unmarked {A = A} t = unmark {A = A} t refl refl

-- Elements of a marked type are carried and composed as elements of the type itself.
postulate
  transp-Marked : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Marked m A) r) (c' : Unchanging A r) (t : Tm Γ (Marked m A [ ⟨ start ⟩I ]T)) →
    transp (Marked m A) r c t refl ≡ mark {A = A [ ⟨ finish ⟩I ]T} (transp A r c' (unmarked {A = A [ ⟨ start ⟩I ]T} t) refl) refl
  comp-Marked : (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Marked m A [ pI ∘ pF ]T)) (a : Tm Γ (Marked m A)) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) →
    comp {A = Marked m A} {r} {s} c u a b refl ≡ mark {A = A} (comp {A = A} {r} {s} c (unmarked {A = A [ pI ∘ pF ]T} u) (unmarked {A = A} a) (cong (unmarked {A = A [ pF ]T}) b) refl) refl
