import Cubes.Decisions

module Valued.GluedTransportMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Agreeing
open import Terms.Gluing
open import Syntax.Glued
open import Terms.GluedLine using (module Glued-line)
open import Terms.GluedMove using (Fit; fit)
open import Terms.GluedOrigins using (module Origins)
open import Terms.GlueMove using (module Given)
open import Terms.TypeMove using (Extending; module Extended)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedLine Variables decisions
open import Valued.GluedLineLaws Variables decisions
open import Valued.GluedMove Variables decisions
open import Valued.GluedOrigins Variables decisions
open import Valued.GluedOriginsLaws Variables decisions
open import Valued.GlueMove Variables decisions
open import Valued.TypeMove Variables decisions
open import Valued.TypeMoveLaws Variables decisions
open import Valued.GluedResults Variables decisions
open import Valued.GluedTransport Variables decisions

-- What an element is carried to is moved along a replacement of variables.
module _ {Γ Δ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) (σ : Subᵛ Δ Γ) (c' : Unchangingᴳᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I)) where
  private
    module B = Originsᵛ g r c t
    module D = Originsᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I) c' (t [ σ ]ᵛ refl)

    h' : Gluingᵛ Δ i
    h' = B.L.g₁ [ σ ]ᴳᵛ

    fit-before : Fitᵛ h' (B.L.middleᵛ [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) D.L.o (moved-further B.L.g₁ r B.stayed-onᵛ σ) (moved-further B.L.g₁ B.L.o B.moved-onᵛ σ)
    fit-before = moved-fit B.origins-fitᵛ σ

    fit-after : Fitᵛ h' D.L.middleᵛ (r [ ⌊ σ ⌋ˢ ]I) D.L.o D.stayed-onᵛ D.moved-onᵛ
    fit-after = D.origins-fitᵛ

    middle-same : B.L.middleᵛ [ σ ]ᵛ refl ≡ω D.L.middleᵛ
    middle-same = Moved-lineᵛ.middle[] g r c t σ c'

    first-same : moved-further B.L.g₁ r B.stayed-onᵛ σ ≡ω D.stayed-onᵛ
    first-same = stayed-on[] g r c t σ c'

    second-same : moved-further B.L.g₁ B.L.o B.moved-onᵛ σ ≡ω D.moved-onᵛ
    second-same = moved-on[] g r c t σ c'

  module _ (e : Equivalentᵛ B.L.g₁) where
    private
      e' : Equivalentᵛ h'
      e' = e [ _↑Fᵛ {r = faceᵛ B.L.g₁} σ ]ᵛ refl

    opaque
     unfolding given-carried

     given-carried-moved : given-carried g r c t e [ σ ]ᵛ refl ≡ω given-carried (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I) c' (t [ σ ]ᵛ refl) e'
     given-carried-moved = transω (given-result-moved B.L.g₁ B.L.middleᵛ r B.L.o B.stayed-onᵛ B.moved-onᵛ B.origins-fitᵛ σ e)
      (same-given h' e' (r [ ⌊ σ ⌋ˢ ]I) D.L.o middle-same first-same second-same fit-before fit-after)
  opaque
   unfolding composed-carried

   composed-carried-moved : (e : Extendingᵛ B.L.g₁) (e' : Extendingᵛ h') → Moved-extending B.L.g₁ e σ e' → composed-carried g r c t e [ σ ]ᵛ refl ≡ω composed-carried (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I) c' (t [ σ ]ᵛ refl) e'
   composed-carried-moved e e' q = transω (composed-result-moved B.L.g₁ B.L.middleᵛ r B.L.o B.stayed-onᵛ B.moved-onᵛ B.origins-fitᵛ σ e e' q)
    (same-composed h' e' (r [ ⌊ σ ⌋ˢ ]I) D.L.o middle-same first-same second-same fit-before fit-after)
