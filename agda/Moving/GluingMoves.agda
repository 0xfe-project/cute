import Cubes.Decisions

module Moving.GluingMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.Equivalences
open import Terms.Carrying
open import Terms.Gluing
open import Syntax.Kan
open import Model.Sorts using (fstω)
open import Cubes.KanTypes Variables using (raw)
import Cubes.Splits
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Faces Variables decisions
open import Moving.Numbers Variables decisions using (numbers)
open import Moving.Functions Variables decisions
open import Moving.Pairs Variables decisions
open import Moving.Paths Variables decisions
open import Moving.Universes Variables decisions
open import Moving.Transport Variables decisions
open import Moving.NumberCompositions Variables decisions using (compositions)
open import Moving.Equivalences Variables decisions
open import Moving.Maps Variables decisions
open import Moving.Carried Variables decisions
open import Valued.Contexts Variables
open import Valued.GivenSource Variables decisions
open import Valued.Faces Variables
open import Valued.Moves Variables using (Kan; Whole-kan; type-of; _[_]ᴷᵛ; transpᵛ)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.Carrying Variables decisions
open import Model.Places sorts substitutions contexts
open Places places
open import Model.Faces sorts substitutions contexts places
open Faces faces
open import Model.Transport sorts substitutions contexts places faces
open Transport transport
import Model.Functions
open Model.Functions sorts substitutions contexts
open Functions functions
open import Model.Compositions sorts substitutions contexts places faces numbers
open import Model.Equivalences sorts substitutions contexts functions pairs paths
open import Model.Gluings sorts substitutions contexts places faces functions pairs paths numbers transport compositions universes
open import Moving.Gluings Variables decisions

same-gluing : {x x' : Source Γ i} {r : Int Γ} {A : Ty (Γ ▷F r) i} {B : Ty Γ i} {m : Tm (Γ ▷F r) (Arrow A (B [ pF ]T))} {h : Gives x r A B m} {h' : Gives x' r A B m} → x ≡ x' → gluing x r A B m h ≡ gluing x' r A B m h'
same-gluing refl = refl

same-gluingᵛ : {x x' : Sourceᵛ Γᵛ i} {r : Int ⌊ Γᵛ ⌋} {A : Kan (Γᵛ ▷Fᵛ r) i} {B : Kan Γᵛ i} {m m' : Tmᵛ (Γᵛ ▷Fᵛ r) (Arrowᵛ (type-of A) (type-of B [ pFᵛ {r = r} ]ᵛᵀ))} {h : Givesᵛ x r A B m} {h' : Givesᵛ x' r A B m'} →
  x ≡ω x' → m ≡ω m' → gluingᵛ x r A B m h ≡ω gluingᵛ x' r A B m' h'
same-gluingᵛ refl refl = refl

opaque
  unfolding Whole-gives as-arrow

  -- A gluing in the model as a gluing together with its values
  gluing-of : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} → Gluingᴹ Γᴹ g → Whole-gluing (with-con Γᴹ) i
  gluing-of {Γᴹ = Γᴹ} {g} gᴹ = gluingᵛ {Γ = with-con Γᴹ} (source-of (sourceᴹ gᴹ)) (face g) (with-kan (onᴹ gᴹ)) (with-kan (underᴹ gᴹ)) (as-arrow (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (both _ (mapᴹ gᴹ))) (gives-of (givesᴹ gᴹ))

  gluing-syn : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) → plain-gluing (gluing-of gᴹ) ≡ g
  gluing-syn gᴹ = same-gluing (source-syn (sourceᴹ gᴹ))
opaque
  unfolding replaced

  replaced-tm : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (X : Whole-ty (with-con Γᴹ) i) → Whole-tm (with-con Γᴹ) X → (σᴹ : Subᴹ Δᴹ Γᴹ σ) {Y : Whole-ty (with-con Δᴹ) i} → Y ≡ω replaced X σᴹ → Whole-tm (with-con Δᴹ) Y
  replaced-tm {Γᴹ = Γᴹ} {Δᴹ} X t σᴹ {Y} e = _[_]ᵛ_ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} {A = X} {Y} t (with-sub σᴹ) e

moved-equivalence : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → Equivalenceᴹ (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ) is Equivalenceᴹ Aᴷ Bᴷ [ σᴹ ]Tᴹ →
  equivalence-of (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ) ≡ω replaced (equivalence-of Aᴷ Bᴷ) σᴹ
moved-equivalence Aᴷ Bᴷ σᴹ v = transω (symω (equivalence-says (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ))) (transω (ty-is′ v) (congω (λ X → replaced X σᴹ) (equivalence-says Aᴷ Bᴷ)))
  where
  opaque
    unfolding replaced type-of

    ty-is′ : Equivalenceᴹ (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ) is Equivalenceᴹ Aᴷ Bᴷ [ σᴹ ]Tᴹ → with-ty (Equivalenceᴹ (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ)) ≡ω replaced (with-ty (Equivalenceᴹ Aᴷ Bᴷ)) σᴹ
    ty-is′ v = ty-is v

opaque
  unfolding gluing-of replaced-tm

  given-moved-terms : {Γ Δ : Conᵛ} {X Y : Tyᵛ Γ i} {X′ Y′ : Tyᵛ Δ i} (t : Tmᵛ Γ X) (σ : Subᵛ Δ Γ) (e : X′ ≡ω X [ σ ]ᵛᵀ) (y : Y ≡ω X) (y' : Y′ ≡ω X′) (e' : Y′ ≡ω Y [ σ ]ᵛᵀ) → t [ σ ]ᵛ e [ idᵛ ]ᵛ y' ≡ω t [ idᵛ ]ᵛ y [ σ ]ᵛ e'
  given-moved-terms t σ refl refl refl refl = refl
  move-source : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → Whole-source (with-con Γᴹ) i → Whole-source (with-con Δᴹ) i
  move-source {Γᴹ = Γᴹ} {Δᴹ} σᴹ x = _[_]ˢᵛ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} x (with-sub σᴹ)

  move-gluing : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → Whole-gluing (with-con Γᴹ) i → Whole-gluing (with-con Δᴹ) i
  move-gluing {Γᴹ = Γᴹ} {Δᴹ} σᴹ x = _[_]ᴳᵛ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} x (with-sub σᴹ)
  source-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {x : Source Γ i} {xᴹ : Sourceᴹ Γᴹ x} {yᴹ : Sourceᴹ Δᴹ (x [ σ ]ˢ)} → MovedSource σᴹ xᴹ yᴹ → source-of yᴹ ≡ω move-source σᴹ (source-of xᴹ)
  source-moved {Γᴹ = Γᴹ} {Δᴹ} {σᴹ = σᴹ} (moved-given {r = r} {rᴹ = rᴹ} {Aᴷ} {Bᴷ} {eᴹ} k v) = congω (givenᵛ {Γ = with-con Δᴹ} (r [ _ ]I) (with-kan (Aᴷ [ upF {rᴹ = rᴹ} σᴹ k ]Tᴹ)) (with-kan (Bᴷ [ σᴹ ]Tᴹ)))
    (given-moved-terms {Γ = with-con (Γᴹ ▷Fᴹ rᴹ)} {with-con (Δᴹ ▷Fᴹ rᴹ [ σᴹ ]Iᴹ)} {X = with-ty (Equivalenceᴹ Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ))} {equivalence-of Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)} {with-ty (Equivalenceᴹ (Aᴷ [ upF {rᴹ = rᴹ} σᴹ k ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ [ pFᴹ {rᴹ = rᴹ [ σᴹ ]Iᴹ} ]Tᴹ))} {equivalence-of (Aᴷ [ upF {rᴹ = rᴹ} σᴹ k ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ [ pFᴹ {rᴹ = rᴹ [ σᴹ ]Iᴹ} ]Tᴹ)}
      (both _ eᴹ) (with-sub (upF {rᴹ = rᴹ} σᴹ k)) (ty-is v) (symω (equivalence-says Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ))) (symω (equivalence-says (Aᴷ [ upF {rᴹ = rᴹ} σᴹ k ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ [ pFᴹ {rᴹ = rᴹ [ σᴹ ]Iᴹ} ]Tᴹ))) (moved-equivalence Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ) (upF {rᴹ = rᴹ} σᴹ k) v))
  source-moved (moved-composed l c' k' b') = refl
  arrows-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) (v : Arrowᴹ (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ) is Arrowᴹ Aᴷ Bᴷ [ σᴹ ]Tᴹ) {m : Tm Γ (Arrow A B)} (mᴹ : Tmᴹ Γᴹ (Arrowᴹ Aᴷ Bᴷ) m) →
    as-arrow (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ) (both _ (_[_]ᴹ_ {Aᴹ = Arrowᴹ Aᴷ Bᴷ} {Bᴹ = Arrowᴹ (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ)} mᴹ σᴹ v)) ≡ω replaced-tm (arrow-of Aᴷ Bᴷ) (as-arrow Aᴷ Bᴷ (both _ mᴹ)) σᴹ (arrow-moved Aᴷ Bᴷ σᴹ)
  arrows-moved Aᴷ Bᴷ σᴹ v mᴹ = refl
  gluing-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {g : Gluing Γ i} {gᴹ : Gluingᴹ Γᴹ g} {hᴹ : Gluingᴹ Δᴹ (g [ σ ]ᴳ)} → Moved σᴹ gᴹ hᴹ → gluing-of hᴹ ≡ω move-gluing σᴹ (gluing-of gᴹ)
  gluing-moved {Γᴹ = Γᴹ} {Δᴹ} {σᴹ = σᴹ} {gᴹ = gᴹ} (moved x k v h) = same-gluingᵛ {Γᵛ = with-con Δᴹ} (source-moved x) (arrows-moved (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (upF {rᴹ = faceᴹ gᴹ} σᴹ k) v (mapᴹ gᴹ))
