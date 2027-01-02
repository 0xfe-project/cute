import Cubes.Decisions

module Valued.GroundedTwo (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
import Terms.TwoFaces
open Terms.TwoFaces using (Problem)
open import Terms.Grounded using (gcomp; gcomp₂)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.TwoFaces Variables decisions
open import Valued.Grounded Variables decisions

module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (o : Int ⌊ Γ ⌋)
    (x : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) (w : Problemᵛ A {r} {s} c o x y a) where
  private module S = Two-facesᵛ A {r} {s} c o x y a (Problemᵛ.x-start w) (Problemᵛ.y-start w) (Problemᵛ.meet w)

  opaque
    gcomp₂ᵛ : Tmᵛ Γ (type-of A)
    gcomp₂ᵛ = gcompᵛ A {S.face} {S.faces} S.on-line S.sides a S.sides-meet

    gcomp₂-is : gcomp₂ᵛ ≡ω gcompᵛ A {S.face} {S.faces} S.on-line S.sides a S.sides-meet
    gcomp₂-is = refl

    gcomp₂-first : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → gcomp₂ᵛ [ σ ]ᵛ refl ≡ω x [ _,Fᵛ_ {r = s} (σ ,Iᵛ finish) (trans (cong (_[ ⌊ σ ⌋ˢ ,I finish ]I) c) f) ]ᵛ refl
    gcomp₂-first σ f = transω (gcomp-first A {S.face} {S.faces} S.on-line S.sides a S.sides-meet σ (cong (_∪ o [ ⌊ σ ⌋ˢ ]I) f))
      (transω (S.side[] (pFᵛ {r = S.faces}) on-face (_,Fᵛ_ {r = S.faces} (σ ,Iᵛ finish) h)) (S.side-first (σ ,Iᵛ finish) h (trans (cong (_[ ⌊ σ ⌋ˢ ,I finish ]I) c) f)))
      where
      h : S.faces [ ⌊ σ ⌋ˢ ,I finish ]I ≡ finish
      h = trans (cong (_[ ⌊ σ ⌋ˢ ,I finish ]I) S.on-line) (cong (_∪ o [ ⌊ σ ⌋ˢ ]I) f)

    gcomp₂-second : ∀ {Δ} (σ : Subᵛ Δ Γ) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → gcomp₂ᵛ [ σ ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ,Iᵛ finish ]ᵛ refl
    gcomp₂-second σ g = transω (gcomp-first A {S.face} {S.faces} S.on-line S.sides a S.sides-meet σ (cong (r [ ⌊ σ ⌋ˢ ]I ∪_) g))
      (transω (S.side[] (pFᵛ {r = S.faces}) on-face (_,Fᵛ_ {r = S.faces} (σ ,Iᵛ finish) h)) (S.side-second (σ ,Iᵛ finish) h g))
      where
      h : S.faces [ ⌊ σ ⌋ˢ ,I finish ]I ≡ finish
      h = cong (s [ ⌊ σ ⌋ˢ ,I finish ]I ∪_) g

    syn-gcomp₂ : (w' : Problem ⌊ type-of A ⌋ᵀ {r} {s} c o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ) → ⌊ gcomp₂ᵛ ⌋ᵗ ≡ gcomp₂ ⌊ type-of A ⌋ᵀ {r} {s} c o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w'
    syn-gcomp₂ w' = trans (syn-gcomp A {S.face} {S.faces} S.on-line S.sides a S.sides-meet (same-terms S.sides-meet)) (with-side syn-side (same-terms S.sides-meet) P.sides-meet)
      where
      module P = Terms.TwoFaces.Two-faces ⌊ type-of A ⌋ᵀ {r} {s} c o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ (Problem.x-start w') (Problem.y-start w') (Problem.meet w')
      opaque
        unfolding Two-facesᵛ.side Terms.TwoFaces.Two-faces.side

        syn-side : ⌊ S.sides ⌋ᵗ ≡ P.sides
        syn-side = refl
      with-side : ∀ {Γ i} {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u u' : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} → u ≡ u' → (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) (b' : a [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl) →
        gcomp A {r} {s} c u a b ≡ gcomp A {r} {s} c u' a b'
      with-side refl b b' = refl

module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (o : Int ⌊ Γ ⌋) where

  module _ (x : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) (w : Problemᵛ A {r} {s} c o x y a) {Δ : Conᵛ} (σ : Subᵛ Δ Γ)
      (w' : Problemᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl)) where
    private
      module Before = Two-facesᵛ A {r} {s} c o x y a (Problemᵛ.x-start w) (Problemᵛ.y-start w) (Problemᵛ.meet w)
      module After = Two-facesᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl)
        (Problemᵛ.x-start w') (Problemᵛ.y-start w') (Problemᵛ.meet w')

    gcomp₂-moved : gcomp₂ᵛ A {r} {s} c o x y a w [ σ ]ᵛ refl ≡ω gcomp₂ᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w'
    gcomp₂-moved = transω (moved-terms σ (gcomp₂-is A {r} {s} c o x y a w)) (transω (gcomp-moved A {Before.face} {Before.faces} Before.on-line Before.sides a Before.sides-meet σ)
      (transω (same-gcomp (A [ σ ]ᴷᵛ) {After.face} {After.faces} After.on-line (sides-moved A {r} {s} c o x y a w σ w') refl (moved-terms (_↑Fᵛ {r = Before.face} σ) Before.sides-meet) After.sides-meet)
        (symω (gcomp₂-is (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w'))))
