module Terms.LargerOperations where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Marked
open import Syntax.Kan
open import Syntax.RaisedOperations
open import Syntax.MarkedOperations
open import Terms.Larger
open import Terms.TwoUniverses

private variable
  k : Nat

-- Carrying an element of a type that was moved to a larger universe is carrying it as an element of the type itself.
upto-unchanging : (e : i ≤ k) {A : Ty (Γ ▷I) i} {r : Int Γ} → Unchanging A r → Unchanging (upto e A) r
upto-unchanging e c = cong (upto e) c

transp-upto : (e : i ≤ k) (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging (upto e A) r) (c' : Unchanging A r) (t : Tm Γ (upto e A [ ⟨ start ⟩I ]T)) →
  transp (upto e A) r c t refl ≡ up {A = A [ ⟨ finish ⟩I ]T} e (transp A r c' (down {A = A [ ⟨ start ⟩I ]T} e t refl refl) refl) refl
transp-upto same A r c c' t = refl
transp-upto (next e) A r c c' t = trans (transp-Up (upto e A) r c (upto-unchanging e {A} c') t)
  (cong (λ v → raise {A = upto e (A [ ⟨ finish ⟩I ]T)} v refl) (transp-upto e A r (upto-unchanging e {A} c') c' (lower {A = upto e (A [ ⟨ start ⟩I ]T)} t refl refl)))

in-larger-unchanging : (e : i ≤ k) {A : Ty (Γ ▷I) i} {r : Int Γ} → Unchanging A r → Unchanging (in-larger e A) r
in-larger-unchanging e c = cong (in-larger e) c

transp-in-larger : (e : i ≤ k) (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging (in-larger e A) r) (c' : Unchanging A r) (t : Tm Γ (in-larger e A [ ⟨ start ⟩I ]T)) →
  transp (in-larger e A) r c t refl ≡ put-in {A = A [ ⟨ finish ⟩I ]T} e (transp A r c' (take-out {A = A [ ⟨ start ⟩I ]T} e t refl refl) refl) refl
transp-in-larger e A r c c' t = trans (transp-Marked (upto e A) r c (upto-unchanging e {A} c') t)
  (cong (λ v → mark {A = upto e (A [ ⟨ finish ⟩I ]T)} v refl) (transp-upto e A r (upto-unchanging e {A} c') c' (unmark {A = upto e (A [ ⟨ start ⟩I ]T)} t refl refl)))
