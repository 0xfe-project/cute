import Cubes.Decisions

module Valued.TwoFaces (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
import Terms.TwoFaces
open Terms.TwoFaces using (Problem; problem; comp₂)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Splits Variables decisions
open import Valued.Covering Variables decisions using (on-both-terms)

-- Composing with sides on two faces, together with the values
module Two-facesᵛ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (o : Int ⌊ Γ ⌋)
    (x : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A))
    (x-start : a [ pFᵛ {r = r} ]ᵛ refl ≡ω x [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (y-start : a [ pFᵛ {r = o} ]ᵛ refl ≡ω y [ ⟨ start ⟩Iᵛ ]ᵛ refl)
    (meet : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (f : s [ ⌊ σ ⌋ˢ ]I ≡ finish) (g : o [ pI ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → x [ _,Fᵛ_ {r = s} σ f ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} (pIᵛ ∘ᵛ σ) g ,Iᵛ (qI [ ⌊ σ ⌋ˢ ]I) ]ᵛ refl) where
  private T = type-of A

  module _ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) where
    first-side : Tmᵛ (Δ ▷Fᵛ s [ ⌊ σ ⌋ˢ ]I) (T [ pIᵛ ∘ᵛ σ ∘ᵛ pFᵛ {r = s [ ⌊ σ ⌋ˢ ]I} ]ᵛᵀ)
    first-side = x [ _↑Fᵛ {r = s} σ ]ᵛ refl

    second-side : Tmᵛ (Δ ▷Fᵛ o [ pI ∘ ⌊ σ ⌋ˢ ]I) (T [ pIᵛ ∘ᵛ σ ∘ᵛ pFᵛ {r = o [ pI ∘ ⌊ σ ⌋ˢ ]I} ]ᵛᵀ)
    second-side = y [ _,Fᵛ_ {r = o} (pIᵛ ∘ᵛ σ ∘ᵛ pFᵛ {r = o [ pI ∘ ⌊ σ ⌋ˢ ]I}) on-face ,Iᵛ (qI [ ⌊ σ ⌋ˢ ∘ pF ]I) ]ᵛ refl

    agree : Agreeᵛ {A = T [ pIᵛ ∘ᵛ σ ]ᵛᵀ} {s [ ⌊ σ ⌋ˢ ]I} {o [ pI ∘ ⌊ σ ⌋ˢ ]I} first-side second-side
    agree = meet (σ ∘ᵛ pFᵛ {r = s [ ⌊ σ ⌋ˢ ]I} ∘ᵛ pFᵛ {r = o [ pI ∘ ⌊ σ ⌋ˢ ∘ pF ]I}) (cong (_[ pF ]I) on-face) on-face

    opaque
      side : (s ∪ o [ pI ]I) [ ⌊ σ ⌋ˢ ]I ≡ finish → Tmᵛ Δ (T [ pIᵛ ∘ᵛ σ ]ᵛᵀ)
      side h = splitᵛ {A = T [ pIᵛ ∘ᵛ σ ]ᵛᵀ} {r = s [ ⌊ σ ⌋ˢ ]I} {o [ pI ∘ ⌊ σ ⌋ˢ ]I} h first-side second-side agree refl

      side-first : (h : (s ∪ o [ pI ]I) [ ⌊ σ ⌋ˢ ]I ≡ finish) (f : s [ ⌊ σ ⌋ˢ ]I ≡ finish) → side h ≡ω x [ _,Fᵛ_ {r = s} σ f ]ᵛ refl
      side-first h f = split-firstᵛ {A = T [ pIᵛ ∘ᵛ σ ]ᵛᵀ} {r = s [ ⌊ σ ⌋ˢ ]I} {o [ pI ∘ ⌊ σ ⌋ˢ ]I} {h} {first-side} {second-side} {agree} {refl} f

      side-second : (h : (s ∪ o [ pI ]I) [ ⌊ σ ⌋ˢ ]I ≡ finish) (g : o [ pI ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → side h ≡ω y [ _,Fᵛ_ {r = o} (pIᵛ ∘ᵛ σ) g ,Iᵛ (qI [ ⌊ σ ⌋ˢ ]I) ]ᵛ refl
      side-second h g = split-secondᵛ {A = T [ pIᵛ ∘ᵛ σ ]ᵛᵀ} {r = s [ ⌊ σ ⌋ˢ ]I} {o [ pI ∘ ⌊ σ ⌋ˢ ]I} {h} {first-side} {second-side} {agree} {refl} g

  opaque
    unfolding side
    side[] : ∀ {Δ Θ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (h : (s ∪ o [ pI ]I) [ ⌊ σ ⌋ˢ ]I ≡ finish) (τ : Subᵛ Θ Δ) → side σ h [ τ ]ᵛ refl ≡ω side (σ ∘ᵛ τ) (cong (_[ ⌊ τ ⌋ˢ ]I) h)
    side[] σ h τ = refl

  face : Int ⌊ Γ ⌋
  face = r ∪ o

  faces : Int (⌊ Γ ⌋ ▷I)
  faces = s ∪ o [ pI ]I

  on-line : faces ≡ face [ pI ]I
  on-line = cong (_∪ o [ pI ]I) c

  sides : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ faces) (T [ pIᵛ ∘ᵛ pFᵛ {r = faces} ]ᵛᵀ)
  sides = side (pFᵛ {r = faces}) on-face

  sides-meet : a [ pFᵛ {r = face} ]ᵛ refl ≡ω sides [ sides-startᵛ {r = face} {faces} on-line ]ᵛ refl
  sides-meet = transω (starts (pFᵛ {r = face}) (trans (cong (_[ pF ,I start ]I) on-line) on-face)) (symω (side[] (pFᵛ {r = faces}) on-face (sides-startᵛ {r = face} {faces} on-line)))
    where
    starts : ∀ {Δ} (σ : Subᵛ Δ Γ) (h : (s ∪ o [ pI ]I) [ ⌊ σ ⌋ˢ ,I start ]I ≡ finish) → a [ σ ]ᵛ refl ≡ω side (σ ,Iᵛ start) h
    starts σ h = on-both-terms {A = T [ σ ]ᵛᵀ} {r = s [ ⌊ σ ⌋ˢ ,I start ]I} {o [ ⌊ σ ⌋ˢ ]I} h
      (transω (transω (moved-terms (_,Fᵛ_ {r = r} (σ ∘ᵛ pFᵛ {r = s [ ⌊ σ ⌋ˢ ,I start ]I}) (trans (sym (cong (_[ (⌊ σ ⌋ˢ ∘ pF) ,I start ]I) c)) on-face)) x-start)
        (symω (side-first ((σ ∘ᵛ pFᵛ {r = s [ ⌊ σ ⌋ˢ ,I start ]I}) ,Iᵛ start) (cong (_[ pF ]I) h) on-face))) (symω (side[] (σ ,Iᵛ start) h (pFᵛ {r = s [ ⌊ σ ⌋ˢ ,I start ]I}))))
      (transω (transω (moved-terms (_,Fᵛ_ {r = o} (σ ∘ᵛ pFᵛ {r = o [ ⌊ σ ⌋ˢ ]I}) on-face) y-start)
        (symω (side-second ((σ ∘ᵛ pFᵛ {r = o [ ⌊ σ ⌋ˢ ]I}) ,Iᵛ start) (cong (_[ pF ]I) h) on-face))) (symω (side[] (σ ,Iᵛ start) h (pFᵛ {r = o [ ⌊ σ ⌋ˢ ]I}))))

  composed : Tmᵛ Γ T
  composed = compᵛ A {face} {faces} on-line sides a sides-meet refl

  -- On each of the faces, the result is where its sides finish.
  composed-first : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → composed [ σ ]ᵛ refl ≡ω x [ _,Fᵛ_ {r = s} (σ ,Iᵛ finish) (trans (cong (_[ ⌊ σ ⌋ˢ ,I finish ]I) c) f) ]ᵛ refl
  composed-first σ f = transω (comp-reachedᵛ {A = A [ σ ]ᴷᵛ} {face [ ⌊ σ ⌋ˢ ]I} {faces [ ⌊ σ ⌋ˢ ↑I ]I} {cong (_[ ⌊ σ ⌋ˢ ↑I ]I) on-line} {sides [ _↑Fᵛ {r = faces} (σ ↑Iᵛ) ]ᵛ refl} {a [ σ ]ᵛ refl} {moved-terms (_↑Fᵛ {r = face} σ) sides-meet} (cong (_∪ o [ ⌊ σ ⌋ˢ ]I) f))
    (transω (side[] (pFᵛ {r = faces}) on-face (_,Fᵛ_ {r = faces} (σ ,Iᵛ finish) h)) (side-first (σ ,Iᵛ finish) h (trans (cong (_[ ⌊ σ ⌋ˢ ,I finish ]I) c) f)))
    where
    h : faces [ ⌊ σ ⌋ˢ ,I finish ]I ≡ finish
    h = trans (cong (_[ ⌊ σ ⌋ˢ ,I finish ]I) on-line) (cong (_∪ o [ ⌊ σ ⌋ˢ ]I) f)

  composed-second : ∀ {Δ} (σ : Subᵛ Δ Γ) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → composed [ σ ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ,Iᵛ finish ]ᵛ refl
  composed-second σ g = transω (comp-reachedᵛ {A = A [ σ ]ᴷᵛ} {face [ ⌊ σ ⌋ˢ ]I} {faces [ ⌊ σ ⌋ˢ ↑I ]I} {cong (_[ ⌊ σ ⌋ˢ ↑I ]I) on-line} {sides [ _↑Fᵛ {r = faces} (σ ↑Iᵛ) ]ᵛ refl} {a [ σ ]ᵛ refl} {moved-terms (_↑Fᵛ {r = face} σ) sides-meet} (cong (r [ ⌊ σ ⌋ˢ ]I ∪_) g))
    (transω (side[] (pFᵛ {r = faces}) on-face (_,Fᵛ_ {r = faces} (σ ,Iᵛ finish) h)) (side-second (σ ,Iᵛ finish) h g))
    where
    h : faces [ ⌊ σ ⌋ˢ ,I finish ]I ≡ finish
    h = cong (s [ ⌊ σ ⌋ˢ ,I finish ]I ∪_) g

record Problemᵛ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (o : Int ⌊ Γ ⌋)
    (x : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) : Propω₁ where
  constructor problemᵛ
  field
    x-start : a [ pFᵛ {r = r} ]ᵛ refl ≡ω x [ sides-startᵛ {r = r} {s} c ]ᵛ refl
    y-start : a [ pFᵛ {r = o} ]ᵛ refl ≡ω y [ ⟨ start ⟩Iᵛ ]ᵛ refl
    meet : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (f : s [ ⌊ σ ⌋ˢ ]I ≡ finish) (g : o [ pI ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → x [ _,Fᵛ_ {r = s} σ f ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} (pIᵛ ∘ᵛ σ) g ,Iᵛ (qI [ ⌊ σ ⌋ˢ ]I) ]ᵛ refl

module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (o : Int ⌊ Γ ⌋)
    (x : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) (w : Problemᵛ A {r} {s} c o x y a) where
  private module W = Problemᵛ w

  opaque
    comp₂ᵛ : Tmᵛ Γ (type-of A)
    comp₂ᵛ = Two-facesᵛ.composed A {r} {s} c o x y a W.x-start W.y-start W.meet

    comp₂-first : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → comp₂ᵛ [ σ ]ᵛ refl ≡ω x [ _,Fᵛ_ {r = s} (σ ,Iᵛ finish) (trans (cong (_[ ⌊ σ ⌋ˢ ,I finish ]I) c) f) ]ᵛ refl
    comp₂-first = Two-facesᵛ.composed-first A {r} {s} c o x y a W.x-start W.y-start W.meet

    comp₂-second : ∀ {Δ} (σ : Subᵛ Δ Γ) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → comp₂ᵛ [ σ ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ,Iᵛ finish ]ᵛ refl
    comp₂-second = Two-facesᵛ.composed-second A {r} {s} c o x y a W.x-start W.y-start W.meet

    syn-comp₂ : (w' : Problem ⌊ type-of A ⌋ᵀ {r} {s} c o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ) → ⌊ comp₂ᵛ ⌋ᵗ ≡ comp₂ ⌊ type-of A ⌋ᵀ {r} {s} c o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w'
    syn-comp₂ w' = with-side syn-side (same-terms (Two-facesᵛ.sides-meet A {r} {s} c o x y a W.x-start W.y-start W.meet))
      (Terms.TwoFaces.Two-faces.sides-meet ⌊ type-of A ⌋ᵀ {r} {s} c o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ (Problem.x-start w') (Problem.y-start w') (Problem.meet w'))
      where
      opaque
        unfolding Two-facesᵛ.side Terms.TwoFaces.Two-faces.side

        syn-side : ⌊ Two-facesᵛ.sides A {r} {s} c o x y a W.x-start W.y-start W.meet ⌋ᵗ ≡ Terms.TwoFaces.Two-faces.sides ⌊ type-of A ⌋ᵀ {r} {s} c o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ (Problem.x-start w') (Problem.y-start w') (Problem.meet w')
        syn-side = refl
      with-side : ∀ {Γ i} {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u u' : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} → u ≡ u' → (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) (b' : a [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl) →
        comp {A = A} {r} {s} c u a b refl ≡ comp {A = A} {r} {s} c u' a b' refl
      with-side refl b b' = refl

module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (o : Int ⌊ Γ ⌋) where
  same-comp₂ : {x x' : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)} {y y' : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)} {a a' : Tmᵛ Γ (type-of A)} → x ≡ω x' → y ≡ω y' → a ≡ω a' →
    (w : Problemᵛ A {r} {s} c o x y a) (w' : Problemᵛ A {r} {s} c o x' y' a') → comp₂ᵛ A {r} {s} c o x y a w ≡ω comp₂ᵛ A {r} {s} c o x' y' a' w'
  same-comp₂ refl refl refl w w' = refl

  module _ (x : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) (w : Problemᵛ A {r} {s} c o x y a) {Δ : Conᵛ} (σ : Subᵛ Δ Γ)
      (w' : Problemᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl)) where
    private
      module Before = Two-facesᵛ A {r} {s} c o x y a (Problemᵛ.x-start w) (Problemᵛ.y-start w) (Problemᵛ.meet w)
      module After = Two-facesᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl)
        (Problemᵛ.x-start w') (Problemᵛ.y-start w') (Problemᵛ.meet w')

    opaque
      unfolding Two-facesᵛ.side

      side-moved : ∀ {Θ} (τ : Subᵛ Θ (Δ ▷Iᵛ)) (h : (s ∪ o [ pI ]I) [ ⌊ σ ⌋ˢ ↑I ∘ ⌊ τ ⌋ˢ ]I ≡ finish) → Before.side ((σ ↑Iᵛ) ∘ᵛ τ) h ≡ω After.side τ h
      side-moved τ h = refl

    sides-moved : Before.sides [ _↑Fᵛ {r = Before.faces} (σ ↑Iᵛ) ]ᵛ refl ≡ω After.sides
    sides-moved = transω (Before.side[] (pFᵛ {r = Before.faces}) on-face (_↑Fᵛ {r = Before.faces} (σ ↑Iᵛ))) (side-moved (pFᵛ {r = After.faces}) on-face)

    opaque
      unfolding comp₂ᵛ

      comp₂-moved : comp₂ᵛ A {r} {s} c o x y a w [ σ ]ᵛ refl ≡ω comp₂ᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w'
      comp₂-moved = with-sides sides-moved (moved-terms (_↑Fᵛ {r = Before.face} σ) Before.sides-meet) After.sides-meet
        where
        with-sides : ∀ {u u'} → u ≡ω u' → (b : Starts (A [ σ ]ᴷᵛ) {Before.face [ ⌊ σ ⌋ˢ ]I} {Before.faces [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) Before.on-line) u (a [ σ ]ᵛ refl)) (b' : Starts (A [ σ ]ᴷᵛ) {After.face} {After.faces} After.on-line u' (a [ σ ]ᵛ refl)) →
          compᵛ (A [ σ ]ᴷᵛ) {Before.face [ ⌊ σ ⌋ˢ ]I} {Before.faces [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) Before.on-line) u (a [ σ ]ᵛ refl) b refl ≡ω compᵛ (A [ σ ]ᴷᵛ) {After.face} {After.faces} After.on-line u' (a [ σ ]ᵛ refl) b' refl
        with-sides refl b b' = refl
