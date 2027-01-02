import Cubes.Decisions

module Valued.GluedOriginsLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Syntax.Kan using (Unchanging)
open import Syntax.Glued using (Glued)
open import Terms.GluedLine using (module Glued-line)
open import Terms.GluedOrigins using (module Origins)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Ways Variables decisions
open import Valued.GluedLine Variables decisions
open import Valued.GluedLineLaws Variables decisions
open import Valued.GluedMove Variables decisions
open import Valued.GluedOrigins Variables decisions

-- The known elements are moved along a replacement of variables.
module _ {Γ Δ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) (σ : Subᵛ Δ Γ) (c' : Unchangingᴳᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I)) where
  private
    module B = Originsᵛ g r c t
    module D = Originsᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I) c' (t [ σ ]ᵛ refl)
    module M = Moved-lineᵛ g r c t σ c'

  opaque
    unfolding Originsᵛ.stayedᵛ

    stayed-along : ∀ {Θ} (τ : Subᵛ Θ Δ) (f : faceᵛ g [ ⌊ σ ∘ᵛ τ ⌋ˢ ,I finish ]I ≡ finish) (a : r [ ⌊ σ ∘ᵛ τ ⌋ˢ ]I ≡ finish) → B.stayedᵛ (σ ∘ᵛ τ) f a ≡ω D.stayedᵛ τ f a
    stayed-along τ f a = refl
  moved-along : ∀ {Θ} (τ : Subᵛ Θ Δ) (f : faceᵛ g [ ⌊ σ ∘ᵛ τ ⌋ˢ ,I finish ]I ≡ finish) (b : B.L.o [ ⌊ σ ∘ᵛ τ ⌋ˢ ]I ≡ finish) → B.movedᵛ (σ ∘ᵛ τ) f b ≡ω D.movedᵛ τ f b
  moved-along τ f b = transω (B.movedᵛ-is (σ ∘ᵛ τ) f b) (transω (moved-terms (_,Fᵛ_ {r = D.L.o} τ b ,Iᵛ finish) M.top-way[]) (symω (D.movedᵛ-is τ f b)))
  stayed-on[] : moved-further B.L.g₁ r B.stayed-onᵛ σ ≡ω D.stayed-onᵛ
  stayed-on[] = transω (B.stayedᵛ[] B.first-place (cong (_[ pF ]I) on-face) on-face (_↑Fᵛ {r = r [ pF ]I} (_↑Fᵛ {r = faceᵛ B.L.g₁} σ))) (stayed-along D.first-place (cong (_[ pF ]I) on-face) on-face)

  moved-on[] : moved-further B.L.g₁ B.L.o B.moved-onᵛ σ ≡ω D.moved-onᵛ
  moved-on[] = transω (B.movedᵛ[] B.second-place (cong (_[ pF ]I) on-face) on-face (_↑Fᵛ {r = B.L.o [ pF ]I} (_↑Fᵛ {r = faceᵛ B.L.g₁} σ))) (moved-along D.second-place (cong (_[ pF ]I) on-face) on-face)
-- Their terms are those without values.
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) (c' : Unchanging (Glued ⌊ g ⌋ᴳ) r) where
  private
    module V = Originsᵛ g r c t
    module P = Origins ⌊ g ⌋ᴳ r c' ⌊ t ⌋ᵗ

  opaque
    unfolding Originsᵛ.stayedᵛ Origins.stayed

    syn-stayed : ⌊ V.stayed-onᵛ ⌋ᵗ ≡ P.stayed-on
    syn-stayed = refl
    syn-moved : ⌊ V.moved-onᵛ ⌋ᵗ ≡ P.moved-on
    syn-moved = cong (_[ _,F_ {r = V.L.o} (pF ∘ pF) on-face ,I finish ] refl) (syn-top-way g r c t c')
