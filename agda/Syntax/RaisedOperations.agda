module Syntax.RaisedOperations where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Kan

lowered : {A : Ty Γ i} → Tm Γ (Up A) → Tm Γ A
lowered {A = A} t = lower {A = A} t refl refl

-- Elements of a raised type are carried and composed as elements of the type itself.
postulate
  transp-Up : (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Up A) r) (c' : Unchanging A r) (t : Tm Γ (Up A [ ⟨ start ⟩I ]T)) →
    transp (Up A) r c t refl ≡ raise {A = A [ ⟨ finish ⟩I ]T} (transp A r c' (lowered {A = A [ ⟨ start ⟩I ]T} t) refl) refl
  comp-Up : (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Up A [ pI ∘ pF ]T)) (a : Tm Γ (Up A)) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) →
    comp {A = Up A} {r} {s} c u a b refl ≡ raise {A = A} (comp {A = A} {r} {s} c (lowered {A = A [ pI ∘ pF ]T} u) (lowered {A = A} a) (cong (lowered {A = A [ pF ]T}) b) refl) refl
