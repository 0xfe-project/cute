module Terms.Faces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces

-- Where the start is the finish, all terms of a type are equal.
all-equal : {A : Ty Γ i} → start {Γ} ≡ finish → (t u : Tm Γ A) → t ≡ u
all-equal e t u = trans (sym (absurd-any e t)) (absurd-any e u)

split-equal : {A : Ty Γ i} {r s : Int Γ} {h : r ∪ s ≡ finish} {t t' : Tm (Γ ▷F r) (A [ pF ]T)} {u u' : Tm (Γ ▷F s) (A [ pF ]T)}
  {a : t [ pF ] refl ≡ u [ second ] refl} {b : t' [ pF ] refl ≡ u' [ second ] refl} → t ≡ t' → u ≡ u' →
  split {A = A} {r} {s} h t u a refl ≡ split {A = A} h t' u' b refl
split-equal refl refl = refl

-- Terms are equal if they are equal on two faces that cover everything.
on-both : {A : Ty Γ i} {r s : Int Γ} → r ∪ s ≡ finish → (t u : Tm Γ A) → t [ pF {r = r} ] refl ≡ u [ pF ] refl → t [ pF {r = s} ] refl ≡ u [ pF ] refl → t ≡ u
on-both {r = r} {s} h t u a b = trans (sym (split-same {r = r} {s} h t)) (trans (split-equal a b) (split-same {r = r} {s} h u))

-- On each face, a split term is what was given there.
module _ {A : Ty Γ i} {r s : Int Γ} {h : r ∪ s ≡ finish} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)} {a : t [ pF ] refl ≡ u [ second ] refl} where
  on-first : split {A = A} {r} {s} h t u a refl [ pF ] refl ≡ t
  on-first = split-first {A = A [ pF ]T} {r = r [ pF ]I} {s [ pF ]I} on-face

  on-second : split {A = A} {r} {s} h t u a refl [ pF ] refl ≡ u
  on-second = split-second {A = A [ pF ]T} {r = r [ pF ]I} {s [ pF ]I} on-face
