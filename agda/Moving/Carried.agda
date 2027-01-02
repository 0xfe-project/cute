import Cubes.Decisions

module Moving.Carried (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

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
open import Valued.Contexts Variables
open import Valued.Functions Variables using (Πᵛ; lamᵛ)
open import Valued.Faces Variables using (pFᵛ)
open import Valued.Moves Variables using (Kan; Whole-kan; type-of; _[_]ᴷᵛ; transpᵛ)
open import Valued.Equivalences Variables decisions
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
open import Model.Equivalences sorts substitutions contexts functions pairs paths
open import Model.Gluings sorts substitutions contexts places faces functions pairs paths numbers transport compositions universes

opaque
  unfolding arrow-of pIᵛ pFᵛ

  transp-of : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {r : Int Γ} (rᴹ : Intᴹ Γᴹ r) → Unchangingᴹ Aᴷ rᴹ → Whole-tm (with-con Γᴹ) (with-ty (Aᴷ [ oneI startᴹ ]Tᴹ)) → {D : Whole-ty (with-con Γᴹ) i} → D ≡ω with-ty (Aᴷ [ oneI finishᴹ ]Tᴹ) → Whole-tm (with-con Γᴹ) D
  transp-of {Γᴹ = Γᴹ} Aᴷ {r} rᴹ c t {D} d = transpᵛ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) r (kan-is c) t {D} d
opaque
  unfolding transp-of transp-with

  transp-says : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {r : Int Γ} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {Dᴷ : Tyᴹ Γᴹ i D} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) (rᴹ : Intᴹ Γᴹ r) (c : Unchangingᴹ Aᴷ rᴹ) (tᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) t) (d : Dᴷ is Aᴷ [ oneI finishᴹ ]Tᴹ) →
    both _ (transp-with {Dᴷ = Dᴷ} Aᴷ rᴹ c tᴹ d) ≡ω transp-of Aᴷ rᴹ c (both t tᴹ) {with-ty Dᴷ} (ty-is d)
  transp-says Aᴷ rᴹ c tᴹ d = refl
opaque
  unfolding map-of-types

  lam-of : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) → Whole-tm (with-con (Γᴹ ▷ᴹ Aᴷ)) (with-ty Bᴷ) → {D : Whole-ty (with-con Γᴹ) i} → D ≡ω map-of-types Aᴷ (with-ty Bᴷ) → Whole-tm (with-con Γᴹ) D
  lam-of {Γᴹ = Γᴹ} Aᴷ Bᴷ t d = lamᵛ {Γᵛ = with-con Γᴹ} {A = with-ty Aᴷ} {with-ty Bᴷ} t d
opaque
  unfolding lam-of lamᵛ

  lam-says : {Γᴹ : Conᴹ Γ} {A D : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) {t : Tm (Γ ▷ A) B} (tᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴷ) Bᴷ t) {Dᴷ : Tyᴹ Γᴹ i D} (d : Dᴷ is Π-with Aᴷ Bᴷ) (d' : with-ty Dᴷ ≡ω map-of-types Aᴷ (with-ty Bᴷ)) →
    _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Dᴷ)} (both _ (lamᴹ {Cᴹ = Dᴷ} {Aᴹ = Aᴷ} {Bᴷ} tᴹ d)) (lam-of Aᴷ Bᴷ (both t tᴹ) d')
  lam-says Aᴷ Bᴷ tᴹ d d' = refl
module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {L : Ty (Γ ▷I) i} {B D : Ty Γ i} (Lᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i L) (Bᴷ : Tyᴹ Γᴹ i B) {Dᴷ : Tyᴹ Γᴹ i D} (v : NowhereChanging Lᴷ) (g : Goes Lᴷ Bᴷ) (h : Comes Lᴷ) (b : Bᴷ is Lᴷ [ oneI finishᴹ ]Tᴹ)
    (d : Dᴷ is Arrowᴹ (Lᴷ [ oneI startᴹ ]Tᴹ) Bᴷ) where
  private
    S : Tyᴹ Γᴹ i (L [ ⟨ start ⟩I ]T)
    S = Lᴷ [ oneI startᴹ ]Tᴹ
    L′ : Tyᴹ (Γᴹ ▷ᴹ S ▷Iᴹ) i (L [ p ↑I ]T)
    L′ = Lᴷ [ upI (pᴹ {Aᴹ = S}) ]Tᴹ
    carried : Tmᴹ (Γᴹ ▷ᴹ S) (L′ [ oneI startᴹ ]Tᴹ) (q refl)
    carried = qᴹ {Aᴹ = S} {L′ [ oneI startᴹ ]Tᴹ} h

  opaque
    unfolding along-mapᴹ

    along-parts : _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Dᴷ)} (both _ (along-mapᴹ Lᴷ Bᴷ {Dᴷ} v g h b d)) (both _ (lamᴹ {Cᴹ = Dᴷ} {Aᴹ = S} {Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ} (transp-with {Dᴷ = Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ} L′ startᴹ v carried g) d))
    along-parts = refl
  opaque
    unfolding lam-of transp-of arrow-of

    along-of : {X : Whole-ty (with-con Γᴹ) i} → X ≡ω arrow-of S Bᴷ → Whole-tm (with-con Γᴹ) X
    along-of {X} e = along-mapᵛ {Γᵛ = with-con Γᴹ} (with-kan Lᴷ) {with-kan Bᴷ} (kan-is b) {X} e
  opaque
    unfolding along-of along-mapᵛ

    along-whole : {X : Whole-ty (with-con Γᴹ) i} (e : X ≡ω arrow-of S Bᴷ) (e' : X ≡ω map-of-types S (with-ty (Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ))) →
      lam-of S (Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ) (transp-of L′ startᴹ v (both _ carried) {with-ty (Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ)} (ty-is g)) {X} e' ≡ω along-of e
    along-whole e e' = refl
  along-says : (e : with-ty Dᴷ ≡ω arrow-of S Bᴷ) → both _ (along-mapᴹ Lᴷ Bᴷ {Dᴷ} v g h b d) ≡ω along-of e
  along-says e = transω along-parts (transω (lam-says S (Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ) (transp-with {Dᴷ = Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ} L′ startᴹ v carried g) {Dᴷ} d e')
    (transω (congω (λ t → lam-of S (Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ) t {with-ty Dᴷ} e') (transp-says {Dᴷ = Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ} L′ startᴹ v carried g)) (along-whole e e')))
    where
    e' : with-ty Dᴷ ≡ω map-of-types S (with-ty (Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ))
    e' = transω (ty-is d) (map-says S (Bᴷ [ pᴹ {Aᴹ = S} ]Tᴹ))
