module Terms.GluedBack where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Ways
open import Terms.Equivalences
open import Terms.Between
open import Terms.Nearest
open import Terms.Gluing
open import Syntax.Glued

-- Following, on a face, the way from an element y to the image of an element there
module Follow {Γ : Con} {i : Nat} (A : Ty Γ i) (y : Tm Γ A) (r o : Int Γ) (T : Ty (Γ ▷F o) i) (f : Tm (Γ ▷F o) (Arrow T (A [ pF ]T))) (z : Tm (Γ ▷F o) (Fibre T (A [ pF ]T) f (y [ pF ] refl))) where
  -- Where r is reached, the way stays at y.
  record Stays : Prop where
    constructor stays
    field
      at-place : ∀ {Δ} (σ : Sub Δ (Γ ▷F o)) (k : Int Δ) → r [ pF ∘ σ ]I ≡ finish →
        way-back-at {T = T [ σ ]T} {A [ pF ∘ σ ]T} {f [ σ ] refl} {y [ pF ∘ σ ] refl} (z [ σ ] refl) refl k refl ≡ y [ pF ∘ σ ] refl

  way : Tm (Γ ▷F o ▷I) (A [ pF ∘ pI ]T)
  way = way-back {T = T} {A [ pF ]T} {f} {y [ pF ] refl} z

  top : Tm (Γ ▷F o) T
  top = element {T = T} {A [ pF ]T} {f} {y [ pF ] refl} z refl refl

  way-start : way [ ⟨ start ⟩I ] refl ≡ y [ pF ] refl
  way-start = way-back-begins {T = T} {A [ pF ]T} {f} {y [ pF ] refl} z

  way-finish : way [ ⟨ finish ⟩I ] refl ≡ call {T = T} {A [ pF ]T} f top
  way-finish = way-back-ends {T = T} {A [ pF ]T} {f} {y [ pF ] refl} z

  module _ (still : Stays) where
    follow-meeting : Meeting A r o (y [ pF ∘ pI ] refl) way y
    follow-meeting = meeting refl (sym way-start) λ σ k a h → sym (trans (way-back-place {T = T} {A [ pF ]T} {f} {y [ pF ] refl} z (_,F_ {r = o} σ h) k) (Stays.at-place still (_,F_ {r = o} σ h) k a))

    below : Tm Γ A
    below = compose A r o (y [ pF ∘ pI ] refl) way y follow-meeting

    below-on : call {T = T} {A [ pF ]T} f top ≡ below [ pF ] refl
    below-on = trans (sym way-finish) (sym (compose-second A r o (y [ pF ∘ pI ] refl) way y follow-meeting pF on-face))

-- Where r is reached, the way stays if the element is one that is taken to y itself.
stays-exactly : {Γ : Con} {A : Ty Γ i} {y : Tm Γ A} {r o : Int Γ} {T : Ty (Γ ▷F o) i} {f : Tm (Γ ▷F o) (Arrow T (A [ pF ]T))} {z : Tm (Γ ▷F o) (Fibre T (A [ pF ]T) f (y [ pF ] refl))}
  (x : ∀ {Δ} (σ : Sub Δ (Γ ▷F o)) → r [ pF ∘ σ ]I ≡ finish → Tm Δ (T [ σ ]T))
  (h : ∀ {Δ} (σ : Sub Δ (Γ ▷F o)) (a : r [ pF ∘ σ ]I ≡ finish) → call {T = T [ σ ]T} {A [ pF ∘ σ ]T} (f [ σ ] refl) (x σ a) ≡ y [ pF ∘ σ ] refl) →
  (∀ {Δ} (σ : Sub Δ (Γ ▷F o)) (a : r [ pF ∘ σ ]I ≡ finish) → z [ σ ] refl ≡ exactly {T = T [ σ ]T} {A [ pF ∘ σ ]T} {f [ σ ] refl} {y [ pF ∘ σ ] refl} (x σ a) (h σ a) refl) → Follow.Stays A y r o T f z
stays-exactly {A = A} {y} {T = T} {f} {z} x h e = Follow.stays λ σ k a → way-of-exact {T = T [ σ ]T} {A [ pF ∘ σ ]T} {f [ σ ] refl} {y [ pF ∘ σ ] refl} {z [ σ ] refl} {x σ a} {h σ a} (e σ a) k

-- An element of a glued type, made of an element y below and an element on the face whose image has a path to y
back : {Γ : Con} (g : Gluing Γ i) (y : Tm Γ (under g)) (r : Int Γ) (z : Tm (Γ ▷F face g) (Fibre (on g) (under g [ pF ]T) (map g) (y [ pF ] refl))) → Follow.Stays (under g) y r (face g) (on g) (map g) z → Tm Γ (Glued g)
back g y r z s = glue {g = g} F.top (F.below s) (F.below-on s) refl
  where module F = Follow (under g) y r (face g) (on g) (map g) z
