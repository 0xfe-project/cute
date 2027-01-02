module Syntax.GluedCompositions where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Fill
open import Terms.TwoFaces
open import Terms.Equivalences using (call)
open import Terms.Gluing
open import Syntax.Glued

-- An element of a glued type where the face is reached, as an element of the type that is given there
at-top : (g : Gluing Γ i) (f : face g ≡ finish) → Tm Γ (Glued g) → Tm Γ (on g [ _,F_ {r = face g} id f ]T)
at-top g f t = t [ id ] sym (Glued-reached g f)

-- There, the element below is what the map gives.
unglue-top : (g : Gluing Γ i) (f : face g ≡ finish) (t : Tm Γ (Glued g)) → call (map g [ _,F_ {r = face g} id f ] refl) (at-top g f t) ≡ unglue {g = g} t refl refl
unglue-top g f t = cong (_[ _,F_ {r = face g} id f ] refl) (unglue-reached g t)

-- Sides and a base in a glued type
module Glued-sides {Γ : Con} {i : Nat} (g : Gluing Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Glued g [ pI ∘ pF ]T)) (a : Tm Γ (Glued g))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
  o : Int Γ
  o = face g

  -- On the face of the gluing, they are sides and a base in the type given there.
  top-line : s [ pF {r = o} ↑I ]I ≡ r [ pF ]I [ pI ]I
  top-line = cong (_[ pF {r = o} ↑I ]I) c

  top-sides : Tm (Γ ▷F o ▷I ▷F s [ pF ↑I ]I) (on g [ pI ∘ pF ]T)
  top-sides = u [ (pF {r = o} ↑I) ↑F ] sym (cong (_[ pI ∘ pF ]T) (Glued-on g))

  top-base : Tm (Γ ▷F o) (on g)
  top-base = on-the-face g a

  top-start : top-base [ pF {r = r [ pF ]I} ] refl ≡ top-sides [ sides-start top-line ] refl
  top-start = cong (_[ pF {r = o} ↑F ] sym (cong (_[ pF ]T) (Glued-on g))) b

  -- The way of their composition
  way : Tm (Γ ▷F o ▷I) (on g [ pI ]T)
  way = Fill.fill (on g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start

  below-sides : Tm (Γ ▷I ▷F s) (under g [ pI ∘ pF ]T)
  below-sides = unglue {g = g [ pI ∘ pF ]ᴳ} u refl refl

  below-way : Tm (Γ ▷F o ▷I) (under g [ pF ∘ pI ]T)
  below-way = call (map g [ pI ] refl) way

  below-base : Tm Γ (under g)
  below-base = unglue {g = g} a refl refl

  below-problem : Problem (under g) {r} {s} c o below-sides below-way below-base
  below-problem = problem (cong (λ v → unglue {g = g [ pF {r = r} ]ᴳ} v refl refl) b)
    (trans (sym (unglue-reached g a)) (cong (call (map g)) (sym (Fill.fill-start (on g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start))))
    λ σ f h → trans (sym (unglue-top (g [ pI ∘ σ ]ᴳ) h (u [ σ ,F f ] refl)))
      (cong (call (map g [ _,F_ {r = o} (pI ∘ σ) h ] refl)) (sym (Fill.fill-on (on g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start ((pI ∘ σ ,F h) ,I (qI [ σ ]I)) (trans (sym (cong (_[ σ ]I) c)) f))))

  below : Tm Γ (under g)
  below = comp₂ (under g) {r} {s} c o below-sides below-way below-base below-problem

-- Composing in a glued type composes below, where the way on the face is mapped down.
-- On the face itself, the glued type is the type that is given there, and so its composition is the one of that type.
postulate
  comp-Glued : (g : Gluing Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Glued g [ pI ∘ pF ]T)) (a : Tm Γ (Glued g)) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) →
    unglue {g = g} (comp {A = Glued g} {r} {s} c u a b refl) refl refl ≡ Glued-sides.below g {r} {s} c u a b
