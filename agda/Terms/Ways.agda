module Terms.Ways where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.TypesEqual
open import Terms.TwoFaces
open import Terms.Grounded

-- An element carried to every place of a line of types
module _ {Γ : Con} {i : Nat} (A : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging A r) where
  forth-line : Ty (Γ ▷I ▷I) i
  forth-line = A [ (pI ∘ pI) ,I (qI [ pI ]I ∩ qI) ]T

  forth-unchanging : Unchanging forth-line (r [ pI ]I ∪ opposite qI)
  forth-unchanging = unchanging-both {A = forth-line} {r [ pI ]I} {opposite qI}
    (cong (_[ ((pI ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ pI ]I})) ,I (qI [ pF ∘ pI ]I ∩ qI) ]T) c)
    (cong (λ k → A [ (pI ∘ pF ∘ pI) ,I (opposite (k [ pI ]I) ∩ qI) ]T) (on-face {r = opposite qI}))

  forth : Tm Γ (A [ ⟨ start ⟩I ]T) → Tm (Γ ▷I) A
  forth t = transp forth-line (r [ pI ]I ∪ opposite qI) forth-unchanging (t [ pI ] refl) refl

  forth-stays : (t : Tm Γ (A [ ⟨ start ⟩I ]T)) (σ : Sub Δ (Γ ▷I)) (f : r [ pI ∘ σ ]I ≡ finish) (e : A [ σ ]T ≡ A [ (pI ∘ σ) ,I start ]T) → forth t [ σ ] refl ≡ t [ pI ∘ σ ] e
  forth-stays t σ f e = transp-reached {A = forth-line [ σ ↑I ]T} (cong (_∪ opposite (qI [ σ ]I)) f)

-- Elements along a line of types, each carried from its place to the finish
module _ {Γ : Con} {i : Nat} (A : Ty (Γ ▷I) i) where
  rest-line : Ty (Γ ▷I ▷I) i
  rest-line = A [ (pI ∘ pI) ,I (qI [ pI ]I ∪ qI) ]T

  rest-unchanging : Unchanging rest-line qI
  rest-unchanging = trans (at-finish qI) (sym (at-finish start))
    where
    at-finish : (k : Int _) → A [ (pI ∘ pF ∘ pI) ,I (qI [ pF ∘ pI ]I ∪ k) ]T ≡ A [ (pI ∘ pF ∘ pI) ,I finish ]T
    at-finish k = cong (λ l → A [ (pI ∘ pF ∘ pI) ,I (l [ pI ]I ∪ k) ]T) {qI [ pF ]I} {finish} (on-face {r = qI})

  arrive : Tm (Γ ▷I) A → Tm (Γ ▷I) (A [ ⟨ finish ⟩I ∘ pI ]T)
  arrive v = transp rest-line qI rest-unchanging v refl

-- Composing with two lines of elements, each on its own face
record Meeting {Γ : Con} {i : Nat} (A : Ty Γ i) (r o : Int Γ) (x : Tm (Γ ▷F r ▷I) (A [ pF ∘ pI ]T)) (y : Tm (Γ ▷F o ▷I) (A [ pF ∘ pI ]T)) (a : Tm Γ A) : Prop where
  constructor meeting
  field
    x-start : a [ pF {r = r} ] refl ≡ x [ ⟨ start ⟩I ] refl
    y-start : a [ pF {r = o} ] refl ≡ y [ ⟨ start ⟩I ] refl
    meet : ∀ {Δ} (σ : Sub Δ Γ) (k : Int Δ) (f : r [ σ ]I ≡ finish) (g : o [ σ ]I ≡ finish) → x [ (σ ,F f) ,I k ] refl ≡ y [ (σ ,F g) ,I k ] refl

on-line-side : (r : Int Γ) → Sub (Γ ▷I ▷F r [ pI ]I) (Γ ▷F r ▷I)
on-line-side r = ((pI ∘ pF) ,F on-face) ,I (qI [ pF ]I)

module _ {Γ : Con} {i : Nat} (A : Ty Γ i) (r o : Int Γ) (x : Tm (Γ ▷F r ▷I) (A [ pF ∘ pI ]T)) (y : Tm (Γ ▷F o ▷I) (A [ pF ∘ pI ]T)) (a : Tm Γ A) (w : Meeting A r o x y a) where
  line-problem : Problem A {r} {r [ pI ]I} refl o (x [ on-line-side r ] refl) y a
  line-problem = problem (Meeting.x-start w) (Meeting.y-start w) λ σ f g → Meeting.meet w (pI ∘ σ) (qI [ σ ]I) f g

  compose : Tm Γ A
  compose = gcomp₂ A {r} {r [ pI ]I} refl o (x [ on-line-side r ] refl) y a line-problem

  compose-first : (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) → compose [ σ ] refl ≡ x [ (σ ,F f) ,I finish ] refl
  compose-first σ f = gcomp₂-first A {r} {r [ pI ]I} refl o (x [ on-line-side r ] refl) y a line-problem σ f

  compose-second : (σ : Sub Δ Γ) (h : o [ σ ]I ≡ finish) → compose [ σ ] refl ≡ y [ (σ ,F h) ,I finish ] refl
  compose-second σ h = gcomp₂-second A {r} {r [ pI ]I} refl o (x [ on-line-side r ] refl) y a line-problem σ h

  -- The same without staying at the base where no side is reached
  compose-plain : Tm Γ A
  compose-plain = comp₂ A {r} {r [ pI ]I} refl o (x [ on-line-side r ] refl) y a line-problem

  compose-plain-first : (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) → compose-plain [ σ ] refl ≡ x [ (σ ,F f) ,I finish ] refl
  compose-plain-first σ f = Two-faces.composed-first A {r} {r [ pI ]I} refl o (x [ on-line-side r ] refl) y a (Problem.x-start line-problem) (Problem.y-start line-problem) (Problem.meet line-problem) σ f

  compose-plain-second : (σ : Sub Δ Γ) (h : o [ σ ]I ≡ finish) → compose-plain [ σ ] refl ≡ y [ (σ ,F h) ,I finish ] refl
  compose-plain-second σ h = Two-faces.composed-second A {r} {r [ pI ]I} refl o (x [ on-line-side r ] refl) y a (Problem.x-start line-problem) (Problem.y-start line-problem) (Problem.meet line-problem) σ h
