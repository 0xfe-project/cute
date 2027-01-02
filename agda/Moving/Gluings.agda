import Cubes.Decisions

module Moving.Gluings (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Valued.Faces Variables using (pFᵛ)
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

-- A gluing together with its values
opaque
  unfolding as-equivalence transp-of Conᵛ idᵛ

  Whole-source : Whole-con → Nat → Setω
  Whole-source Γ i = Sourceᵛ Γ i

  Whole-gluing : Whole-con → Nat → Setω
  Whole-gluing Γ i = Gluingᵛ Γ i

  plain-source : {Γᴹ : Conᴹ Γ} → Whole-source (with-con Γᴹ) i → Source Γ i
  plain-source {Γᴹ = Γᴹ} x = ⌊_⌋ˣ {Γᵛ = with-con Γᴹ} x

  plain-gluing : {Γᴹ : Conᴹ Γ} → Whole-gluing (with-con Γᴹ) i → Gluing Γ i
  plain-gluing {Γᴹ = Γᴹ} x = ⌊_⌋ᴳ {Γᵛ = with-con Γᴹ} x

  source-of : {Γᴹ : Conᴹ Γ} {x : Source Γ i} → Sourceᴹ Γᴹ x → Whole-source (with-con Γᴹ) i
  source-of {Γᴹ = Γᴹ} (givenᴹ {r = r} rᴹ Aᴷ Bᴷ eᴹ) = givenᵛ {Γ = with-con Γᴹ} r (with-kan Aᴷ) (with-kan Bᴷ) (as-equivalence Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ) (both _ eᴹ))
  source-of {Γᴹ = Γᴹ} (composedᴹ {r = r} {s} rᴹ sᴹ c Aᴷ Bᴷ k b) = composedᵛ {Γ = with-con Γᴹ} r {s} (fstω c) (with-kan Aᴷ) (with-kan Bᴷ) (kan-is b)
opaque
  unfolding source-of

  source-syn : {Γᴹ : Conᴹ Γ} {x : Source Γ i} (xᴹ : Sourceᴹ Γᴹ x) → plain-source (source-of xᴹ) ≡ x
  source-syn {Γᴹ = Γᴹ} (givenᴹ {r = r} {A} {B} {e} rᴹ Aᴷ Bᴷ eᴹ) = given-syn {Γᵛ = with-con Γᴹ} r (with-kan Aᴷ) (with-kan Bᴷ) (both e eᴹ) (symω (equivalence-says Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ))) e refl refl
  source-syn (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b) = refl
opaque
  unfolding source-of

  Whole-gives : {Γᴹ : Conᴹ Γ} → Whole-source (with-con Γᴹ) i → {r : Int Γ} (rᴹ : Intᴹ Γᴹ r) {A : Ty (Γ ▷F r) i} {B : Ty Γ i} (Aᴷ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A) (Bᴷ : Tyᴹ Γᴹ i B) → Whole-tm (with-con (Γᴹ ▷Fᴹ rᴹ)) (arrow-of Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) → Propω
  Whole-gives {Γᴹ = Γᴹ} x {r} rᴹ Aᴷ Bᴷ m = Givesᵛ {Γ = with-con Γᴹ} x r (with-kan Aᴷ) (with-kan Bᴷ) m
carried-gives : {Γᴹ : Conᴹ Γ} {x : Whole-source (with-con Γᴹ) i} {r : Int Γ} {rᴹ : Intᴹ Γᴹ r} {A : Ty (Γ ▷F r) i} {B : Ty Γ i} {Aᴷ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A} {Bᴷ : Tyᴹ Γᴹ i B} {m m' : Whole-tm (with-con (Γᴹ ▷Fᴹ rᴹ)) (arrow-of Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ))} →
  m ≡ω m' → Whole-gives x rᴹ Aᴷ Bᴷ m' → Whole-gives x rᴹ Aᴷ Bᴷ m
carried-gives refl h = h
opaque
  unfolding Whole-gives map-from

  given-gives : {Γᴹ : Conᴹ Γ} {r : Int Γ} (rᴹ : Intᴹ Γᴹ r) {A : Ty (Γ ▷F r) i} {B : Ty Γ i} (Aᴷ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A) (Bᴷ : Tyᴹ Γᴹ i B) {e : Tm (Γ ▷F r) (Equivalence A (B [ pF ]T))} (eᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Equivalenceᴹ Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) e) →
    Whole-gives (source-of (givenᴹ rᴹ Aᴷ Bᴷ eᴹ)) rᴹ Aᴷ Bᴷ (map-from Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ) (as-equivalence Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ) (both _ eᴹ)))
  given-gives {Γᴹ = Γᴹ} rᴹ Aᴷ Bᴷ eᴹ = gives-givenᵛ {Γ = with-con Γᴹ}
module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ) {A : Ty (Γ ▷I ▷F s) i} {B : Ty Γ i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A) (Bᴷ : Tyᴹ Γᴹ i B) (k : Starts rᴹ sᴹ)
    (b : Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴷ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) (n : Ends rᴹ sᴹ) (o : Backs rᴹ sᴹ) where
  private
    L : Tyᴹ (Γᴹ ▷Fᴹ rᴹ ▷Iᴹ) i (A [ sides-back {r = r} {s} (fstω c) ]T)
    L = Aᴷ [ sides-backᴹ rᴹ sᴹ {fstω c} o ]Tᴹ
    B′ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i (B [ pF ]T)
    B′ = Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ
    A′ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i (A [ sides-end {r = r} {s} (fstω c) ]T)
    A′ = Aᴷ [ sides-endᴹ rᴹ sᴹ {fstω c} n ]Tᴹ

  module _ (v : NowhereChanging L) (g : Goes L B′) (h : Comes L) (b' : B′ is L [ oneI finishᴹ ]Tᴹ) (d : Arrowᴹ A′ B′ is Arrowᴹ (L [ oneI startᴹ ]Tᴹ) B′) where
    opaque
      unfolding Whole-gives along-of as-arrow

      back-of : Whole-tm (with-con (Γᴹ ▷Fᴹ rᴹ)) (arrow-of A′ B′)
      back-of = back-mapᵛ {Γᵛ = with-con Γᴹ} r {s} (fstω c) (with-kan Aᴷ) (with-kan Bᴷ) (kan-is b)

      back-gives : Whole-gives (source-of (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b)) rᴹ A′ Bᴷ back-of
      back-gives = gives-composedᵛ {Γ = with-con Γᴹ} {c = fstω c} {with-kan Aᴷ} {with-kan Bᴷ} {kan-is b}
      along-back : (e : with-ty (Arrowᴹ A′ B′) ≡ω arrow-of (L [ oneI startᴹ ]Tᴹ) B′) → as-arrow A′ B′ (along-of L B′ {Arrowᴹ A′ B′} v g h b' d e) ≡ω back-of
      along-back e = refl
    composed-gives : Whole-gives (source-of (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b)) rᴹ A′ Bᴷ (as-arrow A′ B′ (both _ (along-mapᴹ L B′ v g h b' d)))
    composed-gives = carried-gives {rᴹ = rᴹ} {Aᴷ = A′} {Bᴷ} (transω (congω (as-arrow A′ B′) (along-says L B′ v g h b' d e)) (along-back e)) back-gives
      where
      e : with-ty (Arrowᴹ A′ B′) ≡ω arrow-of (L [ oneI startᴹ ]Tᴹ) B′
      e = transω (ty-is d) (arrow-says (L [ oneI startᴹ ]Tᴹ) B′)
gives-of : {Γᴹ : Conᴹ Γ} {x : Source Γ i} {xᴹ : Sourceᴹ Γᴹ x} {r : Int Γ} {rᴹ : Intᴹ Γᴹ r} {A : Ty (Γ ▷F r) i} {B : Ty Γ i} {Aᴷ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A} {Bᴷ : Tyᴹ Γᴹ i B} {m : Tm (Γ ▷F r) (Arrow A (B [ pF ]T))} {mᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Arrowᴹ Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) m} →
  Givesᴹ xᴹ rᴹ Aᴷ Bᴷ mᴹ → Whole-gives (source-of xᴹ) rᴹ Aᴷ Bᴷ (as-arrow Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ) (both m mᴹ))
gives-of (gives-givenᴹ {rᴹ = rᴹ} {Aᴷ} {Bᴷ} {eᴹ}) = carried-gives {rᴹ = rᴹ} {Aᴷ = Aᴷ} {Bᴷ} (map-says-from Aᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ) eᴹ) (given-gives rᴹ Aᴷ Bᴷ eᴹ)
gives-of (gives-composedᴹ {rᴹ = rᴹ} {sᴹ} {c} {Aᴷ} {Bᴷ} {k} {b} n o v g h b' d) = composed-gives rᴹ sᴹ c Aᴷ Bᴷ k b n o v g h b' d
