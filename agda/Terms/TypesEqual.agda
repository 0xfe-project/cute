module Terms.TypesEqual where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Terms.Faces
open import Syntax.Kan

-- Types are equal if they are equal on two faces that cover everything.
on-types : {A B : Ty Γ i} {r s : Int Γ} → r ∪ s ≡ finish → A [ pF {r = r} ]T ≡ B [ pF ]T → A [ pF {r = s} ]T ≡ B [ pF ]T → A ≡ B
on-types {A = A} {B} {r} {s} h a b = cong El (on-both {A = U _} {r} {s} h (code A refl) (code B refl) (cong (λ A → code A refl) a) (cong (λ A → code A refl) b))

-- A line of types stays the same where one of two faces is reached if it does so on each of them.
unchanging-both : {A : Ty (Γ ▷I) i} {r s : Int Γ} → Unchanging A r → Unchanging A s → Unchanging A (r ∪ s)
unchanging-both {A = A} {r} {s} c d = on-types {r = r [ pF ∘ pI ]I} {s [ pF ∘ pI ]I} (cong (_[ pI ]I) (on-face {r = r ∪ s}))
  (cong (_[ ((pF ∘ pI ∘ pF) ,F on-face) ,I (qI [ pF ]I) ]T) c) (cong (_[ ((pF ∘ pI ∘ pF) ,F on-face) ,I (qI [ pF ]I) ]T) d)


-- Where the start is the finish, every line of types stays the same.
unchanging-nowhere : {A : Ty (Γ ▷I) i} → Unchanging A start
unchanging-nowhere {A = A} = cong El (all-equal {A = U _} (cong (_[ pI ]I) on-face) (code (A [ pF ↑I ]T) refl) (code (A [ (pF ∘ pI) ,I start ]T) refl))
