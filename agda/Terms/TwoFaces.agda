module Terms.TwoFaces where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Faces

-- Composing with sides on two faces. The sides on the first face are given as for a composition, those on the second as a line of elements.
module Two-faces {Γ : Con} {i : Nat} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (o : Int Γ)
    (x : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (y : Tm (Γ ▷F o ▷I) (A [ pF ∘ pI ]T)) (a : Tm Γ A)
    (x-start : a [ pF {r = r} ] refl ≡ x [ sides-start c ] refl) (y-start : a [ pF {r = o} ] refl ≡ y [ ⟨ start ⟩I ] refl)
    (meet : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (f : s [ σ ]I ≡ finish) (g : o [ pI ∘ σ ]I ≡ finish) → x [ σ ,F f ] refl ≡ y [ (pI ∘ σ ,F g) ,I (qI [ σ ]I) ] refl) where

  module _ {Δ} (σ : Sub Δ (Γ ▷I)) where
    first-side : Tm (Δ ▷F s [ σ ]I) (A [ pI ∘ σ ∘ pF ]T)
    first-side = x [ σ ↑F ] refl

    second-side : Tm (Δ ▷F o [ pI ∘ σ ]I) (A [ pI ∘ σ ∘ pF ]T)
    second-side = y [ (_,F_ {r = o} (pI ∘ σ ∘ pF) on-face) ,I (qI [ σ ∘ pF ]I) ] refl

    agree : first-side [ pF ] refl ≡ second-side [ second {r = s [ σ ]I} {o [ pI ∘ σ ]I} ] refl
    agree = meet (σ ∘ pF ∘ pF) (cong (_[ pF ]I) on-face) on-face

    opaque
      side : (s ∪ o [ pI ]I) [ σ ]I ≡ finish → Tm Δ (A [ pI ∘ σ ]T)
      side h = split {A = A [ pI ∘ σ ]T} {s [ σ ]I} {o [ pI ∘ σ ]I} h first-side second-side agree refl

      side-first : (h : (s ∪ o [ pI ]I) [ σ ]I ≡ finish) (f : s [ σ ]I ≡ finish) → side h ≡ x [ σ ,F f ] refl
      side-first h f = split-first {A = A [ pI ∘ σ ]T} {r = s [ σ ]I} {o [ pI ∘ σ ]I} {h} {first-side} {second-side} {agree} {refl} f

      side-second : (h : (s ∪ o [ pI ]I) [ σ ]I ≡ finish) (g : o [ pI ∘ σ ]I ≡ finish) → side h ≡ y [ (_,F_ {r = o} (pI ∘ σ) g) ,I (qI [ σ ]I) ] refl
      side-second h g = split-second {A = A [ pI ∘ σ ]T} {r = s [ σ ]I} {o [ pI ∘ σ ]I} {h} {first-side} {second-side} {agree} {refl} g

  opaque
    unfolding side
    side[] : ∀ {Δ Θ} (σ : Sub Δ (Γ ▷I)) (h : (s ∪ o [ pI ]I) [ σ ]I ≡ finish) (τ : Sub Θ Δ) → side σ h [ τ ] refl ≡ side (σ ∘ τ) (cong (_[ τ ]I) h)
    side[] σ h τ = refl

  face : Int Γ
  face = r ∪ o

  faces : Int (Γ ▷I)
  faces = s ∪ o [ pI ]I

  on-line : faces ≡ face [ pI ]I
  on-line = cong (_∪ o [ pI ]I) c

  sides : Tm (Γ ▷I ▷F faces) (A [ pI ∘ pF ]T)
  sides = side pF on-face

  sides-meet : a [ pF {r = face} ] refl ≡ sides [ sides-start {r = face} {faces} on-line ] refl
  sides-meet = trans (starts pF (trans (cong (_[ pF ,I start ]I) on-line) on-face)) (sym (side[] pF on-face (sides-start {r = face} {faces} on-line)))
    where
    starts : ∀ {Δ} (σ : Sub Δ Γ) (h : (s ∪ o [ pI ]I) [ σ ,I start ]I ≡ finish) → a [ σ ] refl ≡ side (σ ,I start) h
    starts σ h = on-both {A = A [ σ ]T} {s [ σ ,I start ]I} {o [ σ ]I} h _ _
      (trans (trans (cong (λ v → v [ _,F_ {r = r} (σ ∘ pF) (trans (sym (cong (_[ (σ ∘ pF) ,I start ]I) c)) on-face) ] refl) x-start) (sym (side-first ((σ ∘ pF) ,I start) (cong (_[ pF ]I) h) on-face))) (sym (side[] (σ ,I start) h pF)))
      (trans (trans (cong (λ v → v [ _,F_ {r = o} (σ ∘ pF) on-face ] refl) y-start) (sym (side-second ((σ ∘ pF) ,I start) (cong (_[ pF ]I) h) on-face))) (sym (side[] (σ ,I start) h pF)))

  composed : Tm Γ A
  composed = comp {A = A} {face} {faces} on-line sides a sides-meet refl

  -- On each of the faces, the result is where its sides finish.
  composed-first : ∀ {Δ} (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) → composed [ σ ] refl ≡ x [ (σ ,I finish) ,F trans (cong (_[ σ ,I finish ]I) c) f ] refl
  composed-first σ f = trans (comp-reached {A = A [ σ ]T} {face [ σ ]I} {faces [ σ ↑I ]I} {cong (_[ σ ↑I ]I) on-line} {sides [ σ ↑I ↑F ] refl} {a [ σ ] refl} {cong (λ v → v [ σ ↑F ] refl) sides-meet} (cong (_∪ o [ σ ]I) f))
    (trans (side[] pF on-face ((σ ,I finish) ,F _)) (side-first (σ ,I finish) _ _))

  composed-second : ∀ {Δ} (σ : Sub Δ Γ) (g : o [ σ ]I ≡ finish) → composed [ σ ] refl ≡ y [ (σ ,F g) ,I finish ] refl
  composed-second σ g = trans (comp-reached {A = A [ σ ]T} {face [ σ ]I} {faces [ σ ↑I ]I} {cong (_[ σ ↑I ]I) on-line} {sides [ σ ↑I ↑F ] refl} {a [ σ ] refl} {cong (λ v → v [ σ ↑F ] refl) sides-meet} (cong (r [ σ ]I ∪_) g))
    (trans (side[] pF on-face ((σ ,I finish) ,F _)) (side-second (σ ,I finish) _ _))

-- Sides and a base on two faces, where they start, and where they meet
record Problem {Γ : Con} {i : Nat} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (o : Int Γ) (x : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (y : Tm (Γ ▷F o ▷I) (A [ pF ∘ pI ]T)) (a : Tm Γ A) : Prop where
  constructor problem
  field
    x-start : a [ pF {r = r} ] refl ≡ x [ sides-start c ] refl
    y-start : a [ pF {r = o} ] refl ≡ y [ ⟨ start ⟩I ] refl
    meet : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (f : s [ σ ]I ≡ finish) (g : o [ pI ∘ σ ]I ≡ finish) → x [ σ ,F f ] refl ≡ y [ (pI ∘ σ ,F g) ,I (qI [ σ ]I) ] refl

comp₂ : {Γ : Con} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (o : Int Γ) (x : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (y : Tm (Γ ▷F o ▷I) (A [ pF ∘ pI ]T)) (a : Tm Γ A) → Problem A {r} {s} c o x y a → Tm Γ A
comp₂ A {r} {s} c o x y a w = Two-faces.composed A {r} {s} c o x y a (Problem.x-start w) (Problem.y-start w) (Problem.meet w)
