module Terms.GluedMove where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Equivalences
open import Terms.Nearest
open import Terms.Agreeing
open import Terms.Gluing
open import Syntax.Glued
open import Terms.GluedBack

-- Two elements of the type on the face, known where r and where o is reached, whose image is the element y below
record Fit {Γ : Con} {i : Nat} (h : Gluing Γ i) (y : Tm Γ (under h)) (r o : Int Γ) (u : Tm (Γ ▷F face h ▷F r [ pF ]I) (on h [ pF ]T)) (v : Tm (Γ ▷F face h ▷F o [ pF ]I) (on h [ pF ]T)) : Prop where
  constructor fit
  field
    first-image : call {T = on h [ pF ]T} {under h [ pF ∘ pF ]T} (map h [ pF ] refl) u ≡ y [ pF ∘ pF ] refl
    second-image : call {T = on h [ pF ]T} {under h [ pF ∘ pF ]T} (map h [ pF ] refl) v ≡ y [ pF ∘ pF ] refl
    agreed : Agreeing (on h) (r [ pF ]I) (o [ pF ]I) u v

same-exactly : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {x x' : Tm Γ T} → x ≡ x' → (h : call {T = T} {B} f x ≡ y) (h' : call {T = T} {B} f x' ≡ y) →
  exactly {T = T} {B} {f} {y} x h refl ≡ exactly {T = T} {B} {f} {y} x' h' refl
same-exactly refl h h' = refl

-- The element of a glued type that is made of y, once the elements known on the face are extended to the whole face
module Moved {Γ : Con} {i : Nat} (h : Gluing Γ i) (y : Tm Γ (under h)) (r o : Int Γ) (u : Tm (Γ ▷F face h ▷F r [ pF ]I) (on h [ pF ]T)) (v : Tm (Γ ▷F face h ▷F o [ pF ]I) (on h [ pF ]T)) (w : Fit h y r o u v) where
  -- The elements on the face whose image is y, up to a path
  Reaching : Ty (Γ ▷F face h) i
  Reaching = Fibre (on h) (under h [ pF ]T) (map h) (y [ pF ] refl)

  opaque
    first-known : Tm (Γ ▷F face h ▷F r [ pF ]I) (Reaching [ pF ]T)
    first-known = exactly {T = on h [ pF ]T} {under h [ pF ∘ pF ]T} {map h [ pF ] refl} {y [ pF ∘ pF ] refl} u (Fit.first-image w) refl

    second-known : Tm (Γ ▷F face h ▷F o [ pF ]I) (Reaching [ pF ]T)
    second-known = exactly {T = on h [ pF ]T} {under h [ pF ∘ pF ]T} {map h [ pF ] refl} {y [ pF ∘ pF ] refl} v (Fit.second-image w) refl

    known-agree : Agreeing Reaching (r [ pF ]I) (o [ pF ]I) first-known second-known
    known-agree = agreeing λ σ a b → same-exactly {T = on h [ σ ]T} {under h [ pF ∘ σ ]T} {map h [ σ ] refl} {y [ pF ∘ σ ] refl} (agree (Fit.agreed w) σ a b) _ _

    first-exact : ∀ {Δ} (σ : Sub Δ (Γ ▷F face h)) (a : r [ pF ∘ σ ]I ≡ finish) {x : Tm Δ (on h [ σ ]T)} (e : call {T = on h [ σ ]T} {under h [ pF ∘ σ ]T} (map h [ σ ] refl) x ≡ y [ pF ∘ σ ] refl) → x ≡ u [ _,F_ {r = r [ pF ]I} σ a ] refl →
      exactly {T = on h [ σ ]T} {under h [ pF ∘ σ ]T} {map h [ σ ] refl} {y [ pF ∘ σ ] refl} x e refl ≡ first-known [ _,F_ {r = r [ pF ]I} σ a ] refl
    first-exact σ a e refl = refl

    second-exact : ∀ {Δ} (σ : Sub Δ (Γ ▷F face h)) (b : o [ pF ∘ σ ]I ≡ finish) {x : Tm Δ (on h [ σ ]T)} (e : call {T = on h [ σ ]T} {under h [ pF ∘ σ ]T} (map h [ σ ] refl) x ≡ y [ pF ∘ σ ] refl) → x ≡ v [ _,F_ {r = o [ pF ]I} σ b ] refl →
      exactly {T = on h [ σ ]T} {under h [ pF ∘ σ ]T} {map h [ σ ] refl} {y [ pF ∘ σ ] refl} x e refl ≡ second-known [ _,F_ {r = o [ pF ]I} σ b ] refl
    second-exact σ b e refl = refl

  -- An element on the whole face that agrees with those known before
  record Lift : Set where
    constructor lift
    field
      lifted : Tm (Γ ▷F face h) Reaching
      lifted-first : ∀ {Δ} (σ : Sub Δ (Γ ▷F face h)) (a : r [ pF ∘ σ ]I ≡ finish) → lifted [ σ ] refl ≡ first-known [ _,F_ {r = r [ pF ]I} σ a ] refl
      lifted-second : ∀ {Δ} (σ : Sub Δ (Γ ▷F face h)) (b : o [ pF ∘ σ ]I ≡ finish) → lifted [ σ ] refl ≡ second-known [ _,F_ {r = o [ pF ]I} σ b ] refl

  module _ (l : Lift) where
    open Lift l

    way-still : Follow.Stays (under h) y r (face h) (on h) (map h) lifted
    way-still = stays-exactly {A = under h} {y} {r} {face h} {on h} {map h} {lifted} (λ σ a → u [ _,F_ {r = r [ pF ]I} σ a ] refl) (λ σ a → cong (_[ _,F_ {r = r [ pF ]I} σ a ] refl) (Fit.first-image w)) λ σ a → trans (lifted-first σ a) (sym (first-exact σ a (cong (_[ _,F_ {r = r [ pF ]I} σ a ] refl) (Fit.first-image w)) refl))

    result : Tm Γ (Glued h)
    result = back h y r lifted way-still
