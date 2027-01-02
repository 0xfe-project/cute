module Terms.Grounded where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Faces
open import Syntax.Kan
open import Terms.TwoFaces

-- Where a face and its opposite are both reached, the start is the finish.
nowhere : {r : Int Γ} → r ≡ finish → opposite r ≡ finish → start {Γ} ≡ finish
nowhere refl e = e

module _ {Γ : Con} {i : Nat} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (a : Tm Γ A) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
  -- Composing where the base stays the same as long as no side is reached
  ground-problem : Problem A {r} {s} c (opposite r) u (a [ pF ∘ pI ] refl) a
  ground-problem = problem b refl λ σ f g → all-equal (nowhere (trans (sym (cong (_[ σ ]I) c)) f) g) _ _

  gcomp : Tm Γ A
  gcomp = comp₂ A {r} {s} c (opposite r) u (a [ pF ∘ pI ] refl) a ground-problem

-- The same with sides on two faces
gcomp₂ : {Γ : Con} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (o : Int Γ) (x : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (y : Tm (Γ ▷F o ▷I) (A [ pF ∘ pI ]T)) (a : Tm Γ A) → Problem A {r} {s} c o x y a → Tm Γ A
gcomp₂ A {r} {s} c o x y a w = gcomp A {S.face} {S.faces} S.on-line S.sides a S.sides-meet
  where module S = Two-faces A {r} {s} c o x y a (Problem.x-start w) (Problem.y-start w) (Problem.meet w)

gcomp-first : {Γ : Con} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (a : Tm Γ A) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl)
  (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) → gcomp A {r} {s} c u a b [ σ ] refl ≡ u [ (σ ,I finish) ,F trans (cong (_[ σ ,I finish ]I) c) f ] refl
gcomp-first A {r} {s} c u a b σ f = Two-faces.composed-first A {r} {s} c (opposite r) u (a [ pF ∘ pI ] refl) a (Problem.x-start w) (Problem.y-start w) (Problem.meet w) σ f
  where w = ground-problem A {r} {s} c u a b

module _ {Γ : Con} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (o : Int Γ) (x : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (y : Tm (Γ ▷F o ▷I) (A [ pF ∘ pI ]T)) (a : Tm Γ A) (w : Problem A {r} {s} c o x y a) where
  private module S = Two-faces A {r} {s} c o x y a (Problem.x-start w) (Problem.y-start w) (Problem.meet w)

  gcomp₂-first : ∀ {Δ} (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) → gcomp₂ A {r} {s} c o x y a w [ σ ] refl ≡ x [ (σ ,I finish) ,F trans (cong (_[ σ ,I finish ]I) c) f ] refl
  gcomp₂-first σ f = trans (gcomp-first A {S.face} {S.faces} S.on-line S.sides a S.sides-meet σ (cong (_∪ o [ σ ]I) f))
    (trans (S.side[] pF on-face (_,F_ {r = S.faces} (σ ,I finish) h)) (S.side-first (σ ,I finish) h (trans (cong (_[ σ ,I finish ]I) c) f)))
    where
    h : S.faces [ σ ,I finish ]I ≡ finish
    h = trans (cong (_[ σ ,I finish ]I) S.on-line) (cong (_∪ o [ σ ]I) f)

  gcomp₂-second : ∀ {Δ} (σ : Sub Δ Γ) (g : o [ σ ]I ≡ finish) → gcomp₂ A {r} {s} c o x y a w [ σ ] refl ≡ y [ (σ ,F g) ,I finish ] refl
  gcomp₂-second σ g = trans (gcomp-first A {S.face} {S.faces} S.on-line S.sides a S.sides-meet σ (cong (r [ σ ]I ∪_) g))
    (trans (S.side[] pF on-face (_,F_ {r = S.faces} (σ ,I finish) h)) (S.side-second (σ ,I finish) h g))
    where
    h : S.faces [ σ ,I finish ]I ≡ finish
    h = cong (s [ σ ,I finish ]I ∪_) g
