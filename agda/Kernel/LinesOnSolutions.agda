module Kernel.LinesOnSolutions where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Kan using (Unchanging)
open import Terms.Faces using (all-equal)
open import Terms.TypesEqual using (on-types)
open import Kernel.Heff hiding (Int; each)
open import Kernel.IntervalCorrect
open import Kernel.Mentioned
open import Kernel.Worlds
open import Kernel.SolvedFaces
import Kernel.Interval as K

-- A line of types stays the same where one of two faces holds, if it does so on each of them.
unchanging-both : {A : Ty (Γ ▷I) i} {r s : Int Γ} → Unchanging A r → Unchanging A s → Unchanging A (r ∪ s)
unchanging-both {A = A} {r} {s} c d = on-types {r = r [ pF ∘ pI ]I} {s [ pF ∘ pI ]I} (cong (_[ pI ]I) (on-face {r = r ∪ s}))
  (cong (_[ ((pF ∘ pI ∘ pF) ,F on-face) ,I (qI [ pF ]I) ]T) c) (cong (_[ ((pF ∘ pI ∘ pF) ,F on-face) ,I (qI [ pF ]I) ]T) d)

-- Every line does so on a face that never holds.
unchanging-nowhere : {A : Ty (Γ ▷I) i} {r : Int Γ} → start {Γ ▷F r} ≡ finish → Unchanging A r
unchanging-nowhere {A = A} {r} h = cong El (all-equal {A = U _} (cong (_[ pI ]I) h) (code (A [ pF {r = r} ↑I ]T) refl) (code (A [ (pF {r = r} ∘ pI) ,I start ]T) refl))

-- It also does so on a face if it stays the same in the world where the face holds.
unchanging-there : {A : Ty (Γ ▷I) i} {ρ : World Γ} {f : K.Face} (W : Where-it-holds ρ f) → A [ W .to-it ↑I ]T ≡ A [ (W .to-it ∘ pI) ,I start ]T → Unchanging A (Meaning.face (given ρ) f)
unchanging-there {A = A} W e = trans (cong (λ σ → A [ σ ↑I ]T) (sym (W .and-back))) (trans (cong (_[ W .from-it ↑I ]T) e) (cong (λ σ → A [ (σ ∘ pI) ,I start ]T) (W .and-back)))

-- The kernel looks at the faces of a point that are consistent. The line stays the same where the point is at the finish, if it does so on each of them.
module _ {Γ : Con} (at : Nat → Int Γ) (A : Ty (Γ ▷I) i) where
  open Meaning at

  Stays-on : K.Face → Prop
  Stays-on f = Unchanging A (face f)

  unchanging-on-faces : ∀ fs → Every Stays-on (list-keepIf K.consistent fs) → Unchanging A (faces fs)
  unchanging-on-faces [] es = unchanging-nowhere {A = A} on-face
  unchanging-on-faces (f ∷ fs) es with answer (K.consistent f)
  ... | yes c = by (if-yes c) es
    where
    by : ∀ {gs} → gs ≡ f ∷ list-keepIf K.consistent fs → Every Stays-on gs → Unchanging A (face f ∪ faces fs)
    by refl (e ∷ es) = unchanging-both {A = A} {face f} {faces fs} e (unchanging-on-faces fs es)
  ... | no c = unchanging-both {A = A} {face f} {faces fs} (unchanging-nowhere {A = A} never) (unchanging-on-faces fs (by (if-no c) es))
    where
    never : start ≡ finish
    never = consistent-right (λ n → at n [ pF {r = face f} ]I) f c (trans (sym (face-moved at pF f)) on-face)
    by : ∀ {gs hs} → gs ≡ hs → Every Stays-on gs → Every Stays-on hs
    by refl es = es

kept-mentioned : {P : K.Face → Prop} (fs : List K.Face) → Every P fs → Every P (list-keepIf K.consistent fs)
kept-mentioned [] [] = []
kept-mentioned {P} (f ∷ fs) (h ∷ hs) with K.consistent f
... | True = h ∷ kept-mentioned fs hs
... | False = kept-mentioned fs hs

solutions-mentioned : {P : Nat → Prop} (r : K.Interval) → Mentions.Point-in P r → Every (Mentions.Face-in P) (K.solutions r)
solutions-mentioned (K.Join fs) (Mentions.in-faces m) = kept-mentioned fs m

unchanging-on-solutions : {ρ : World Γ} {r : K.Interval} {k : Int Γ} (A : Ty (Γ ▷I) i) → Point-is ρ r k → Every (Stays-on (given ρ) A) (K.solutions r) → Unchanging A k
unchanging-on-solutions {Γ = Γ} {ρ = ρ} {K.Join fs} A p es = by (p .stands-for id (given ρ) (given-agrees ρ)) (unchanging-on-faces (given ρ) A fs es)
  where
  by : {k l : Int Γ} → k ≡ l → Unchanging A k → Unchanging A l
  by refl c = c
