module Terms.Along where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.TypesEqual

-- Sides and a base in types that change along a line. Each side is carried to the finish from the place where it is,
-- the base is carried there from the start, and then they are composed in the type at the finish.
module Along {Γ : Con} {i : Nat} (L : Ty (Γ ▷I) i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (L [ pF ]T)) (a : Tm Γ (L [ ⟨ start ⟩I ]T))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where

  rest : Ty (Γ ▷I ▷F s ▷I) _
  rest = L [ (pI ∘ pF ∘ pI) ,I (qI [ pF ∘ pI ]I ∪ qI) ]T

  rest-unchanging : Unchanging rest (qI [ pF ]I)
  rest-unchanging = trans (at-finish qI) (sym (at-finish start))
    where
    at-finish : (k : Int _) → L [ (pI ∘ pF ∘ pF ∘ pI) ,I (qI [ pF ∘ pF ∘ pI ]I ∪ k) ]T ≡ L [ (pI ∘ pF ∘ pF ∘ pI) ,I finish ]T
    at-finish k = cong (λ l → L [ (pI ∘ pF ∘ pF ∘ pI) ,I (l [ pI ]I ∪ k) ]T) {qI [ pF ∘ pF ]I} {finish} (on-face {r = qI [ pF ]I})

  arrived : Tm (Γ ▷I ▷F s) (L [ ⟨ finish ⟩I ∘ pI ∘ pF ]T)
  arrived = transp rest (qI [ pF ]I) rest-unchanging u refl

  arrived-base : Tm Γ (L [ ⟨ finish ⟩I ]T)
  arrived-base = transp L start (unchanging-nowhere {A = L}) a refl

  composed : Tm Γ (L [ ⟨ finish ⟩I ]T)
  composed = comp {A = L [ ⟨ finish ⟩I ]T} {r} {s} c arrived arrived-base (cong (λ v → transp (L [ pF ↑I ]T) start (unchanging-nowhere {A = L [ pF ↑I ]T}) v refl) b) refl

  composed-reached : (f : r ≡ finish) → composed ≡ u [ sides-finish c f ] refl
  composed-reached f = comp-reached {A = L [ ⟨ finish ⟩I ]T} {r} {s} f

-- Wherever the face is reached, the result is where the sides finish.
along-on : (L : Ty (Γ ▷I) i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (L [ pF ]T)) (a : Tm Γ (L [ ⟨ start ⟩I ]T)) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl)
  (τ : Sub Δ Γ) (f : r [ τ ]I ≡ finish) (g : s [ τ ,I finish ]I ≡ finish) → Along.composed L {r} {s} c u a b [ τ ] refl ≡ u [ (τ ,I finish) ,F g ] refl
along-on L {r} {s} c u a b τ f g = Along.composed-reached (L [ τ ↑I ]T) {r [ τ ]I} {s [ τ ↑I ]I} (cong (_[ τ ↑I ]I) c) (u [ τ ↑I ↑F ] refl) (a [ τ ] refl) (cong (λ v → v [ τ ↑F ] refl) b) f

comp-on : (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (a : Tm Γ A) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl)
  (τ : Sub Δ Γ) (f : r [ τ ]I ≡ finish) (g : s [ τ ,I finish ]I ≡ finish) → comp {A = A} {r} {s} c u a b refl [ τ ] refl ≡ u [ (τ ,I finish) ,F g ] refl
comp-on A {r} {s} c u a b τ f g = comp-reached {A = A [ τ ]T} {r [ τ ]I} {s [ τ ↑I ]I} {cong (_[ τ ↑I ]I) c} {u [ τ ↑I ↑F ] refl} {a [ τ ] refl} {cong (λ v → v [ τ ↑F ] refl) b} f

-- Composing sides and a base along a line that is equal to one type everywhere is composing them in that type.
module _ {Γ : Con} {i : Nat} (A : Ty Γ i) {L : Ty (Γ ▷I) i} (e : L ≡ A [ pI ]T) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (L [ pF ]T)) (a : Tm Γ (L [ ⟨ start ⟩I ]T)) where
  sides-in : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)
  sides-in = u [ id ] cong (_[ pF ]T) (sym e)

  base-in : Tm Γ A
  base-in = a [ id ] cong (_[ ⟨ start ⟩I ]T) (sym e)

starts-in : {Γ : Con} (A : Ty Γ i) {L : Ty (Γ ▷I) i} (e : L ≡ A [ pI ]T) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (L [ pF ]T)) (a : Tm Γ (L [ ⟨ start ⟩I ]T)) →
  a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl → base-in A e {r} {s} c u a [ pF {r = r} ] refl ≡ sides-in A e {r} {s} c u a [ sides-start c ] refl
starts-in A refl c u a b = b

-- Known only by its laws
opaque
  comp-in : {Γ : Con} (A : Ty Γ i) {L : Ty (Γ ▷I) i} (e : L ≡ A [ pI ]T) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (L [ pF ]T)) (a : Tm Γ (L [ ⟨ start ⟩I ]T)) → a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl → Tm Γ A
  comp-in A e {r} {s} c u a b = comp {A = A} {r} {s} c (sides-in A e {r} {s} c u a) (base-in A e {r} {s} c u a) (starts-in A e {r} {s} c u a b) refl

  comp-in-on : (A : Ty Γ i) {L : Ty (Γ ▷I) i} (e : L ≡ A [ pI ]T) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (L [ pF ]T)) (a : Tm Γ (L [ ⟨ start ⟩I ]T)) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl)
    (τ : Sub Δ Γ) (f : r [ τ ]I ≡ finish) (g : s [ τ ,I finish ]I ≡ finish) (d : A [ τ ]T ≡ L [ τ ,I finish ]T) → comp-in A {L} e {r} {s} c u a b [ τ ] refl ≡ u [ (τ ,I finish) ,F g ] d
  comp-in-on A refl {r} {s} c u a b τ f g d = comp-on A {r} {s} c u a b τ f g
