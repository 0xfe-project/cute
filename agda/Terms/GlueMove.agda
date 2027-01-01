module Terms.GlueMove where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
open import Terms.Equivalences
open import Terms.Nearest
open import Terms.Extension
open import Terms.Gluing
open import Syntax.Glued
open import Terms.GluedMove

-- A proof that the map on the face is an equivalence
Equivalent : Gluing Γ i → Set
Equivalent {Γ} g = Tm (Γ ▷F face g) (Proven (on g) (under g [ pF ]T) (map g))

given-equivalent : (r : Int Γ) (T : Ty (Γ ▷F r) i) (B : Ty Γ i) (e : Tm (Γ ▷F r) (Equivalence T (B [ pF ]T))) → Equivalent (given-by r T B e)
given-equivalent r T B e = proof-of {T = T} {B [ pF ]T} e

-- For a type glued along an equivalence, the element on the face comes from the proof of the equivalence.
module Given {Γ : Con} {i : Nat} (h : Gluing Γ i) (e : Equivalent h) (y : Tm Γ (under h)) (r o : Int Γ) (u : Tm (Γ ▷F face h ▷F r [ pF ]I) (on h [ pF ]T)) (v : Tm (Γ ▷F face h ▷F o [ pF ]I) (on h [ pF ]T)) (w : Fit h y r o u v) where
  open Moved h y r o u v w

  only : Tm (Γ ▷F face h) (Single Reaching)
  only = app {A = under h [ pF ]T} {Single (Fibre (on h [ p ]T) (under h [ pF ∘ p ]T) (map h [ p ] refl) (q refl))}
    e (Proven-is (on h) (under h [ pF ]T) (map h)) (y [ pF ] refl) refl

  private module N = Extend Reaching only (r [ pF ]I) (o [ pF ]I) first-known second-known known-agree

  glue-lift : Lift
  glue-lift = lift N.nearest N.nearest-first N.nearest-second

  opaque
    given-result : Tm Γ (Glued h)
    given-result = result glue-lift

    given-result-is : given-result ≡ result glue-lift
    given-result-is = refl
