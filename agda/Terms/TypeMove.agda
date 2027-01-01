module Terms.TypeMove where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Faces
open import Terms.JoinedFaces
open import Syntax.Kan
open import Terms.Equivalences
open import Terms.Nearest
open import Terms.Carrying
open import Terms.Arrived
open import Terms.Gluing
open import Syntax.Glued
open import Terms.GluedMove

-- The map on the face lets an element that is given on a further face, together with its image, be extended to the whole.
record Extending (g : Gluing Γ i) : Set where
  constructor extending
  field
    extend : (w : Int (Γ ▷F face g)) (y : Tm (Γ ▷F face g) (under g [ pF ]T)) (x : Tm (Γ ▷F face g ▷F w) (on g [ pF ]T)) →
      call {T = on g [ pF ]T} {under g [ pF ∘ pF ]T} (map g [ pF ] refl) x ≡ y [ pF ] refl → Tm (Γ ▷F face g) (Fibre (on g) (under g [ pF ]T) (map g) y)
    extend-on : (w : Int (Γ ▷F face g)) (y : Tm (Γ ▷F face g) (under g [ pF ]T)) (x : Tm (Γ ▷F face g ▷F w) (on g [ pF ]T)) (h : call {T = on g [ pF ]T} {under g [ pF ∘ pF ]T} (map g [ pF ] refl) x ≡ y [ pF ] refl)
      {Δ : Con} (σ : Sub Δ (Γ ▷F face g)) (f : w [ σ ]I ≡ finish) → extend w y x h [ σ ] refl ≡
        exactly {T = on g [ σ ]T} {under g [ pF ∘ σ ]T} {map g [ σ ] refl} {y [ σ ] refl} (x [ σ ,F f ] refl) (cong (_[ σ ,F f ] refl) h) refl

-- A composition of types can do so along its sides.
composed-extending : (r : Int Γ) {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (A : Ty (Γ ▷I ▷F s) i) (B : Ty Γ i) (b : B [ pF {r = r} ]T ≡ A [ sides-start c ]T) → Extending (composed-by r {s} c A B b)
composed-extending r {s} c A B b = extending (arrived (A [ sides-back c ]T) b) (arrived-on (A [ sides-back c ]T) b)

-- The element on the face, from the elements that are known there
module Extended {Γ : Con} {i : Nat} (h : Gluing Γ i) (e : Extending h) (y : Tm Γ (under h)) (r o : Int Γ) (u : Tm (Γ ▷F face h ▷F r [ pF ]I) (on h [ pF ]T)) (v : Tm (Γ ▷F face h ▷F o [ pF ]I) (on h [ pF ]T)) (w : Fit h y r o u v) where
  open Moved h y r o u v w

  either : Int (Γ ▷F face h)
  either = (r ∪ o) [ pF ]I

  private module K = Joined {A = on h} {r [ pF ]I} {o [ pF ]I} u v (Fit.agreed w)

  known : Tm (Γ ▷F face h ▷F either) (on h [ pF ]T)
  known = K.joined

  image : ∀ {Δ} (σ : Sub Δ (Γ ▷F face h)) → Tm Δ (on h [ σ ]T) → Tm Δ (under h [ pF ∘ σ ]T)
  image σ = call {T = on h [ σ ]T} {under h [ pF ∘ σ ]T} (map h [ σ ] refl)

  known-image : image pF known ≡ y [ pF ∘ pF ] refl
  known-image = on-both {A = under h [ pF ∘ pF ]T} {r [ pF ∘ pF ]I} {o [ pF ∘ pF ]I} on-face _ _
    (trans (cong (image (pF ∘ pF)) (K.joined-first (pF ∘ pF) (cong (_[ pF ]I) on-face) on-face)) (cong (_[ _,F_ {r = r [ pF ]I} (pF ∘ pF) on-face ] refl) (Fit.first-image w)))
    (trans (cong (image (pF ∘ pF)) (K.joined-second (pF ∘ pF) (cong (_[ pF ]I) on-face) on-face)) (cong (_[ _,F_ {r = o [ pF ]I} (pF ∘ pF) on-face ] refl) (Fit.second-image w)))

  extended : Lift
  extended = lift (Extending.extend e either (y [ pF ] refl) known known-image)
    (λ σ a → trans (Extending.extend-on e either (y [ pF ] refl) known known-image σ (cong (_∪ o [ pF ∘ σ ]I) a))
      (first-exact σ a _ (K.joined-first σ (cong (_∪ o [ pF ∘ σ ]I) a) a)))
    (λ σ b → trans (Extending.extend-on e either (y [ pF ] refl) known known-image σ (cong (r [ pF ∘ σ ]I ∪_) b))
      (second-exact σ b _ (K.joined-second σ (cong (r [ pF ∘ σ ]I ∪_) b) b)))

  opaque
    composed-result : Tm Γ (Glued h)
    composed-result = result extended

    composed-result-is : composed-result ≡ result extended
    composed-result-is = refl
