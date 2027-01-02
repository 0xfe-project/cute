import Cubes.Decisions

module Moving.UniverseLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Moving.GluingMoves Variables decisions
open import Moving.Placed Variables
open import Moving.Said Variables
open import Syntax.Glued
open import Valued.GluedType Variables decisions
open import Valued.GluedKinds Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GlueOperations Variables decisions
open import Valued.GluedWhole Variables decisions
open import Model.Sorts using (Σω; _,_)
open import Moving.GluedTypes Variables decisions
open import Valued.Gluing Variables decisions
open import Valued.GluedTerms Variables decisions using (glueᵛ)
open import Moving.GlueOperations Variables decisions
open import Moving.Compositions Variables decisions using (comp-with; terms-are)
import Model.Universes
open import Syntax.Universes
open Model.Universes sorts substitutions contexts
open Universes universes
open Compositions compositions
open import Moving.GlueLaws Variables decisions
open import Cubes.KanUniverse Variables using (codeʷ)
open import Valued.Codes Variables
open import Valued.UniverseType Variables decisions using (Uᴷ)
open import Valued.UniverseLaws Variables decisions
open import Valued.GluedTypes Variables decisions using (Compositionᴷ)
open import Valued.Joins Variables using (compᵛ; same-terms; sides-startᵛ)
import Valued.Joins as J

opaque
  unfolding whole-U transp-with type-of pIᵛ pFᵛ Uᵛ

  universe-kan : {Γᴹ : Conᴹ Γ} (i : Nat) → with-kan (Uᴹ {Γᴹ = Γᴹ} i) ≡ω whole-U Γᴹ i
  universe-kan {Γᴹ = Γᴹ} i = said-same _ (whole-U Γᴹ i) (whole-U-says Γᴹ i)
  transp-in-U : {Γᴹ : Conᴹ Γ} {r : Int Γ} {t : Tm Γ (U i)} {D : Ty Γ (suc i)} {Dᴷ : Tyᴹ Γᴹ (suc i) D} (rᴹ : Intᴹ Γᴹ r) (c : Unchangingᴹ (Uᴹ {Γᴹ = Γᴹ ▷Iᴹ} i) rᴹ) (a : Uᴹ i [ oneI startᴹ ]Tᴹ is Uᴹ i [ idᴹ ]Tᴹ)
    (tᴹ : Tmᴹ Γᴹ (Uᴹ i) t) (d : Dᴷ is Uᴹ i [ oneI finishᴹ ]Tᴹ) (d' : Dᴷ is Uᴹ i [ idᴹ ]Tᴹ) →
    Same Dᴷ (transpᴹ {Dᴹ = Dᴷ} (Uᴹ i) rᴹ c (_[_]ᴹ_ {Aᴹ = Uᴹ i} {Bᴹ = Uᴹ i [ oneI startᴹ ]Tᴹ} tᴹ idᴹ a) d) (_[_]ᴹ_ {Aᴹ = Uᴹ i} {Bᴹ = Dᴷ} tᴹ idᴹ d')
  transp-in-U {Γᴹ = Γᴹ} {r = r} {Dᴷ = Dᴷ} rᴹ c a tᴹ d d' = parts-of {Aᴷ = Dᴷ} (carried-in-U {Γᵛ = with-con Γᴹ} (universe-kan _) r (kan-is c) {with-ty (Uᴹ _)} {with-ty Dᴷ} refl (both _ tᴹ) (ty-is a) (ty-is d) (ty-is d'))

opaque
  unfolding type-of pIᵛ pFᵛ

  U-of : (Γᴹ : Conᴹ Γ) (i : Nat) → Whole-ty (with-con Γᴹ) (suc i)
  U-of Γᴹ i = Uᵛ {Γᵛ = with-con Γᴹ} i

  U-kan : (Γᴹ : Conᴹ Γ) (i : Nat) → Whole-kan (with-con Γᴹ) (suc i)
  U-kan Γᴹ i = Uᴷ {Γᵛ = with-con Γᴹ} i

  code-with : {Γᴹ : Conᴹ Γ} {X : Ty Γ (suc i)} (Xᴷ : Tyᴹ Γᴹ (suc i) X) → with-ty Xᴷ ≡ω U-of Γᴹ i → Whole-kan (with-con Γᴹ) i → Whole-tm (with-con Γᴹ) (with-ty Xᴷ)
  code-with {Γᴹ = Γᴹ} Xᴷ e A = _[_]ᵛ_ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Γᴹ} {B = with-ty Xᴷ} (codeᵛ A) idᵛ e

opaque
  unfolding whole-U code-with Uᵛ

  universe-is : (Γᴹ : Conᴹ Γ) (i : Nat) → with-kan (Uᴹ {Γᴹ = Γᴹ} i) ≡ω U-kan Γᴹ i
  universe-is Γᴹ i = universe-kan i

  universe-says : {Γᴹ : Conᴹ Γ} {X : Ty Γ (suc i)} (Xᴷ : Tyᴹ Γᴹ (suc i) X) → Xᴷ is Uᴹ i → with-ty Xᴷ ≡ω U-of Γᴹ i
  universe-says Xᴷ e = ty-is e

  code-is : {Γᴹ : Conᴹ Γ} {X : Ty Γ (suc i)} (Xᴷ : Tyᴹ Γᴹ (suc i) X) (e : Xᴷ is Uᴹ i) {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (e' : with-ty Xᴷ ≡ω U-of Γᴹ i) → _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Xᴷ)} (both _ (codeᴹ {Xᴹ = Xᴷ} Aᴷ e)) (code-with Xᴷ e' (with-kan Aᴷ))
  code-is Xᴷ e Aᴷ e' = refl
opaque
  unfolding code-with

  composed-type : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {A : Ty (Γ ▷I ▷F s) i} {B : Ty Γ i} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ) (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A) (Bᴷ : Tyᴹ Γᴹ i B) (k : Starts rᴹ sᴹ)
    (b : Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴷ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) → Whole-kan (with-con Γᴹ) i
  composed-type {Γᴹ = Γᴹ} {r = r} {s} rᴹ sᴹ c Aᴷ Bᴷ k b = Compositionᴷ {Γ = with-con Γᴹ} r {s} (fstω c) (with-kan Aᴷ) (with-kan Bᴷ) (kan-is b)
opaque
  unfolding composed-type glued-of source-of

  glued-composed : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {A : Ty (Γ ▷I ▷F s) i} {B : Ty Γ i} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ) (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A) (Bᴷ : Tyᴹ Γᴹ i B) (k : Starts rᴹ sᴹ)
    (b : Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴷ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) {T : Ty (Γ ▷F r) i} {Tᴷ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i T} {m : Tm (Γ ▷F r) (Arrow T (B [ pF ]T))} {mᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Arrowᴹ Tᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) m}
    {h : Gives (composed r {s} (fstω c) A B (fstω b)) r T B m} (g : Givesᴹ (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b) rᴹ Tᴷ Bᴷ mᴹ) →
    glued-of (gluing-of {g = gluing _ r T B m h} (gluingᴹ (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b) rᴹ Tᴷ Bᴷ mᴹ g)) ≡ω composed-type rᴹ sᴹ c Aᴷ Bᴷ k b
  glued-composed rᴹ sᴹ c Aᴷ Bᴷ k b g = refl

-- Compositions whose sides and base are given together with their values
opaque
  unfolding type-of pIᵛ pFᵛ

  Meets-of : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ) →
    Whole-tm (with-con (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ)) (with-ty (Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ)) → Whole-tm (with-con Γᴹ) (with-ty Aᴷ) → Prop
  Meets-of {Γᴹ = Γᴹ} Aᴷ {r} {s} rᴹ sᴹ c u a = J.Starts Variables {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) {r} {s} (fstω c) u a

  comp-of : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ)
    (u : Whole-tm (with-con (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ)) (with-ty (Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ))) (a : Whole-tm (with-con Γᴹ) (with-ty Aᴷ)) → Meets-of Aᴷ rᴹ sᴹ c u a → {X : Whole-ty (with-con Γᴹ) i} → X ≡ω with-ty Aᴷ → Whole-tm (with-con Γᴹ) X
  comp-of {Γᴹ = Γᴹ} Aᴷ {r} {s} rᴹ sᴹ c u a b {X} e = compᵛ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) {r} {s} (fstω c) u a b {X} e
opaque
  unfolding comp-of comp-with

  meets-are : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ) {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A}
    (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ Aᴷ a) (k : Starts rᴹ sᴹ) (n : Aside Aᴷ rᴹ sᴹ {fstω c} k) → Meets Aᴷ rᴹ sᴹ (fstω c) uᴹ aᴹ k n → Meets-of Aᴷ rᴹ sᴹ c (both _ uᴹ) (both _ aᴹ)
  meets-are Aᴷ rᴹ sᴹ c uᴹ aᴹ k n b = terms-are {Aᴷ = Aᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ} b

  comp-says : {Γᴹ : Conᴹ Γ} {A X : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Xᴷ : Tyᴹ Γᴹ i X) {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ) {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A}
    (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ Aᴷ a) (k : Starts rᴹ sᴹ) (n : Aside Aᴷ rᴹ sᴹ {fstω c} k) (b : Meets Aᴷ rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴷ is Aᴷ) →
    _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Xᴷ)} (both _ (comp-with Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e)) (comp-of Aᴷ rᴹ sᴹ c (both _ uᴹ) (both _ aᴹ) (meets-are Aᴷ rᴹ sᴹ c uᴹ aᴹ k n b) {with-ty Xᴷ} (ty-is e))
  comp-says Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e = refl
opaque
  unfolding code-with pIᵛ pFᵛ

  elements-of : {Γᴹ : Conᴹ Γ} → Whole-tm (with-con Γᴹ) (U-of Γᴹ i) → Whole-kan (with-con Γᴹ) i
  elements-of {Γᴹ = Γᴹ} a = Elᵛ {Γᵛ = with-con Γᴹ} a

  in-U : {Γᴹ : Conᴹ Γ} {X : Ty Γ (suc i)} (Xᴷ : Tyᴹ Γᴹ (suc i) X) → Whole-tm (with-con Γᴹ) (with-ty Xᴷ) → U-of Γᴹ i ≡ω with-ty Xᴷ → Whole-tm (with-con Γᴹ) (U-of Γᴹ i)
  in-U {Γᴹ = Γᴹ} Xᴷ t w = _[_]ᵛ_ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Γᴹ} {A = with-ty Xᴷ} {B = U-of Γᴹ _} t idᵛ w
opaque
  unfolding elements-of Uᵛ

  U-is : {Γᴹ : Conᴹ Γ} (i : Nat) → U-of Γᴹ i ≡ω with-ty (Uᴹ {Γᴹ = Γᴹ} i)
  U-is i = refl

  elements-are : {Γᴹ : Conᴹ Γ} {X : Ty Γ (suc i)} (Xᴷ : Tyᴹ Γᴹ (suc i) X) {t : Tm Γ X} (tᴹ : Tmᴹ Γᴹ Xᴷ t) (w : Uᴹ i is Xᴷ [ idᴹ ]Tᴹ) (w' : U-of Γᴹ i ≡ω with-ty Xᴷ) →
    with-kan (Elᴹ (_[_]ᴹ_ {Aᴹ = Xᴷ} {Bᴹ = Uᴹ i} tᴹ idᴹ w)) ≡ω elements-of (in-U Xᴷ (both _ tᴹ) w')
  elements-are Xᴷ tᴹ w w' = refl
  elements-at : {Γᴹ : Conᴹ Γ} {t : Tm Γ (U i)} (tᴹ : Tmᴹ Γᴹ (Uᴹ i) t) (w' : U-of Γᴹ i ≡ω with-ty (Uᴹ {Γᴹ = Γᴹ} i)) → with-kan (Elᴹ tᴹ) ≡ω elements-of (in-U (Uᴹ i) (both _ tᴹ) w')
  elements-at tᴹ w' = refl
module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ) where
  opaque
    unfolding composed-type comp-of elements-of

    Fit-of : Whole-kan (with-con (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ)) i → Whole-kan (with-con Γᴹ) i → Prop
    Fit-of A B = B [ pFᵛ {Γᵛ = with-con Γᴹ} {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {Γᵛ = with-con Γᴹ} {r = r} {s} (fstω c) ]ᴷᵛ

    composition-of : (A : Whole-kan (with-con (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ)) i) (B : Whole-kan (with-con Γᴹ) i) → Fit-of A B → Whole-kan (with-con Γᴹ) i
    composition-of A B b = Compositionᴷ {Γ = with-con Γᴹ} r {s} (fstω c) A B b
    fit-is : {A : Ty (Γ ▷I ▷F s) i} {B : Ty Γ i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A) (Bᴷ : Tyᴹ Γᴹ i B) (k : Starts rᴹ sᴹ) → Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴷ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ → Fit-of (with-kan Aᴷ) (with-kan Bᴷ)
    fit-is Aᴷ Bᴷ k b = kan-is b

    composition-is : {A : Ty (Γ ▷I ▷F s) i} {B : Ty Γ i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A) (Bᴷ : Tyᴹ Γᴹ i B) (k : Starts rᴹ sᴹ) (b : Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴷ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) →
      composition-of (with-kan Aᴷ) (with-kan Bᴷ) (fit-is Aᴷ Bᴷ k b) ≡ω composed-type rᴹ sᴹ c Aᴷ Bᴷ k b
    composition-is Aᴷ Bᴷ k b = refl

  opaque
    unfolding composition-of

    comp-of-U : {X : Ty Γ (suc i)} {Xᴷ : Tyᴹ Γᴹ (suc i) X} (Vᴷ : Tyᴹ Γᴹ (suc i) (U i)) → with-kan Vᴷ ≡ω U-kan Γᴹ i → (A : Whole-tm (with-con (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ)) (with-ty (Vᴷ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ))) (B : Whole-tm (with-con Γᴹ) (with-ty Vᴷ)) (b : Meets-of Vᴷ rᴹ sᴹ c A B)
      (e : with-ty Xᴷ ≡ω with-ty Vᴷ) (e' : with-ty Xᴷ ≡ω U-of Γᴹ i) (w : U-of (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i ≡ω with-ty (Vᴷ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ)) (w' : U-of Γᴹ i ≡ω with-ty Vᴷ)
      {A' : Whole-kan (with-con (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ)) i} {B' : Whole-kan (with-con Γᴹ) i} → A' ≡ω elements-of (in-U (Vᴷ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ) A w) → B' ≡ω elements-of (in-U Vᴷ B w') → (f : Fit-of A' B') →
      comp-of Vᴷ rᴹ sᴹ c A B b {with-ty Xᴷ} e ≡ω code-with Xᴷ e' (composition-of A' B' f)
    comp-of-U {Xᴷ = Xᴷ} Vᴷ v A B b e e' w w' {A'} {B'} a₀ b₀ f = composed-in-U-as {Γᵛ = with-con Γᴹ} {K = with-kan Vᴷ} v {r} {s} (fstω c) A B b {with-ty Xᴷ} e w w' e' (code-with Xᴷ e') (λ D → refl) composition-of (λ D E g → refl) {A'} {B'} a₀ b₀ f

  -- A composition of types in the universe is the code of a glued type.
  comp-in-U : {A : Tm (Γ ▷I ▷F s) (U i)} {B : Tm Γ (U i)} {X : Ty Γ (suc i)} {Xᴷ : Tyᴹ Γᴹ (suc i) X} (Aᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) A) (Bᴹ : Tmᴹ Γᴹ (Uᴹ i) B) (k : Starts rᴹ sᴹ) (m : Aside (Uᴹ i) rᴹ sᴹ {fstω c} k)
    (b : Meets (Uᴹ i) rᴹ sᴹ (fstω c) Aᴹ Bᴹ k m) (e : Xᴷ is Uᴹ i) (v : U-of (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i ≡ω with-ty (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ)) (e' : with-ty Xᴷ ≡ω U-of Γᴹ i)
    {A' : Ty (Γ ▷I ▷F s) i} {B' : Ty Γ i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A') (Bᴷ : Tyᴹ Γᴹ i B') → with-kan Aᴷ ≡ω elements-of (in-U (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ) (both _ Aᴹ) v) → with-kan Bᴷ ≡ω elements-of (in-U (Uᴹ i) (both _ Bᴹ) (U-is i)) →
    (b' : Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴷ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) →
    _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Xᴷ)} (both _ (compᴹ {Aᴹ = Uᴹ i} {Xᴷ} {rᴹ} {sᴹ} c Aᴹ Bᴹ k m b e)) (code-with Xᴷ e' (composed-type rᴹ sᴹ c Aᴷ Bᴷ k b'))
  comp-in-U {Xᴷ = Xᴷ} Aᴹ Bᴹ k m b e v e' Aᴷ Bᴷ a₀ b₀ b' = transω (comp-says (Uᴹ i) Xᴷ rᴹ sᴹ c Aᴹ Bᴹ k m b e)
    (transω (comp-of-U {Xᴷ = Xᴷ} (Uᴹ i) (universe-is Γᴹ i) (both _ Aᴹ) (both _ Bᴹ) (meets-are (Uᴹ i) rᴹ sᴹ c Aᴹ Bᴹ k m b) (ty-is e) e' v (U-is i) a₀ b₀ (fit-is Aᴷ Bᴷ k b'))
      (congω (code-with Xᴷ e') (composition-is Aᴷ Bᴷ k b')))

-- A code in the model as a code together with its values
coded : {Γᴹ : Conᴹ Γ} {X : Ty Γ (suc i)} (Xᴷ : Tyᴹ Γᴹ (suc i) X) (e : Xᴷ is Uᴹ i) {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {D : Whole-kan (with-con Γᴹ) i} → with-kan Aᴷ ≡ω D → _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Xᴷ)} (both _ (codeᴹ {Xᴹ = Xᴷ} Aᴷ e)) (code-with Xᴷ (universe-says Xᴷ e) D)
coded Xᴷ e Aᴷ refl = code-is Xᴷ e Aᴷ (universe-says Xᴷ e)
opaque
  unfolding elements-of Uᵛ

  sides-in-U : {Γᴹ : Conᴹ Γ} {s : Int (Γ ▷I)} (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (i : Nat) → U-of (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i ≡ω with-ty (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ)
  sides-in-U sᴹ i = refl

comp-is-glued : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {A : Tm (Γ ▷I ▷F s) (U i)} {B : Tm Γ (U i)} {X : Ty Γ (suc i)} {Xᴷ : Tyᴹ Γᴹ (suc i) X} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ)
  (Aᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) A) (Bᴹ : Tmᴹ Γᴹ (Uᴹ i) B) (k : Starts rᴹ sᴹ) (m : Aside (Uᴹ i) rᴹ sᴹ {fstω c} k) (b : Meets (Uᴹ i) rᴹ sᴹ (fstω c) Aᴹ Bᴹ k m) (e : Xᴷ is Uᴹ i)
  {A' : Ty (Γ ▷I ▷F s) i} {B' : Ty Γ i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A') (Bᴷ : Tyᴹ Γᴹ i B') → with-kan Aᴷ ≡ω elements-of (in-U (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ) (both _ Aᴹ) (sides-in-U sᴹ i)) → with-kan Bᴷ ≡ω elements-of (in-U (Uᴹ i) (both _ Bᴹ) (U-is i)) →
  (b' : Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴷ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) {T : Ty (Γ ▷F r) i} {Tᴷ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i T} {h : Tm (Γ ▷F r) (Arrow T (B' [ pF ]T))} {hᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Arrowᴹ Tᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) h} {h' : Gives (composed r {s} (fstω c) A' B' (fstω b')) r T B' h}
  (g : Givesᴹ (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b') rᴹ Tᴷ Bᴷ hᴹ) →
  Same Xᴷ (compᴹ {Aᴹ = Uᴹ i} {Xᴷ} {rᴹ} {sᴹ} c Aᴹ Bᴹ k m b e) (codeᴹ {Xᴹ = Xᴷ} (Glued-with {g = gluing _ r T B' h h'} (gluingᴹ (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b') rᴹ Tᴷ Bᴷ hᴹ g)) e)
comp-is-glued {Xᴷ = Xᴷ} rᴹ sᴹ c Aᴹ Bᴹ k m b e Aᴷ Bᴷ a₀ b₀ b' g = parts-of {Aᴷ = Xᴷ} (transω (comp-in-U rᴹ sᴹ c {Xᴷ = Xᴷ} Aᴹ Bᴹ k m b e (sides-in-U sᴹ _) (universe-says Xᴷ e) Aᴷ Bᴷ a₀ b₀ b')
  (symω (coded Xᴷ e (Glued-with (gluingᴹ (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b') rᴹ _ Bᴷ _ g)) (transω (Glued-with-is (gluingᴹ (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b') rᴹ _ Bᴷ _ g)) (glued-composed rᴹ sᴹ c Aᴷ Bᴷ k b' g)))))

-- The same where the sides and the base are the elements of types in the universe
comp-of-elements : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {A : Tm (Γ ▷I ▷F s) (U i)} {B : Tm Γ (U i)} {X : Ty Γ (suc i)} {Xᴷ : Tyᴹ Γᴹ (suc i) X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s} {c : OnLine rᴹ sᴹ} {k : Starts rᴹ sᴹ}
  {A' : Ty (Γ ▷I ▷F s) i} {B' : Ty Γ i} {Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A'} {Bᴷ : Tyᴹ Γᴹ i B'} {b' : Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴷ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ}
  {T : Ty (Γ ▷F r) i} {Tᴷ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i T} {h : Tm (Γ ▷F r) (Arrow T (B' [ pF ]T))} {hᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Arrowᴹ Tᴷ (Bᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) h} {h' : Gives (composed r {s} (fstω c) A' B' (fstω b')) r T B' h}
  (g : Givesᴹ (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b') rᴹ Tᴷ Bᴷ hᴹ) (Aᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) A) (Bᴹ : Tmᴹ Γᴹ (Uᴹ i) B) (m : Aside (Uᴹ i) rᴹ sᴹ {fstω c} k) (b : Meets (Uᴹ i) rᴹ sᴹ (fstω c) Aᴹ Bᴹ k m) (e : Xᴷ is Uᴹ i) →
  with-kan Aᴷ ≡ω elements-of (in-U (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ) (both _ Aᴹ) (sides-in-U sᴹ i)) → with-kan Bᴷ ≡ω elements-of (in-U (Uᴹ i) (both _ Bᴹ) (U-is i)) →
  Same Xᴷ (compᴹ {Aᴹ = Uᴹ i} {Xᴷ} {rᴹ} {sᴹ} c Aᴹ Bᴹ k m b e) (codeᴹ {Xᴹ = Xᴷ} (Glued-with {g = gluing _ r T B' h h'} (gluingᴹ (composedᴹ rᴹ sᴹ c Aᴷ Bᴷ k b') rᴹ Tᴷ Bᴷ hᴹ g)) e)
comp-of-elements {Xᴷ = Xᴷ} {rᴹ} {sᴹ} {c} {k} {Aᴷ = Aᴷ} {Bᴷ} {b'} g Aᴹ Bᴹ m b e a₀ b₀ = comp-is-glued {Xᴷ = Xᴷ} rᴹ sᴹ c Aᴹ Bᴹ k m b e Aᴷ Bᴷ a₀ b₀ b' g
