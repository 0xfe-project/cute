import Cubes.Decisions

module Moving.Maps (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Terms.Equivalences
open import Cubes.KanTypes Variables using (raw)
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Functions Variables decisions
open import Moving.Pairs Variables decisions
open import Moving.Paths Variables decisions
open import Moving.Equivalences Variables decisions
open import Valued.Contexts Variables
open import Valued.Functions Variables using (Πᵛ)
open import Valued.Pairs Variables using (Σᵛ; part₁ᵛ)
open import Valued.Moves Variables using (Kan; Whole-kan; type-of; _[_]ᴷᵛ)
open import Valued.Equivalences Variables decisions
open import Valued.EquivalenceTypes Variables decisions
open import Model.Equivalences sorts substitutions contexts functions pairs paths

-- The first part of a pair stays the same when the type of the pair is given in another way.
same-first : {A : Tyᵛ Γᵛ i} {P Q : Tyᵛ (Γᵛ ▷ᵛ A) i} {X Y D : Tyᵛ Γᵛ i} (t : Tmᵛ Γᵛ X) (e : X ≡ω Σᵛ A P) (e' : Y ≡ω X) (e'' : Y ≡ω Σᵛ A Q) (d : D ≡ω A) → P ≡ω Q → part₁ᵛ {A = A} {P} t e d ≡ω part₁ᵛ {A = A} {Q} (t [ idᵛ ]ᵛ e') e'' d
same-first t e refl e'' d refl = refl

module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) where
  opaque
    unfolding equivalence-of

    as-equivalence : Whole-tm (with-con Γᴹ) (with-ty (Equivalenceᴹ Aᴷ Bᴷ)) → Whole-tm (with-con Γᴹ) (equivalence-of Aᴷ Bᴷ)
    as-equivalence t = _[_]ᵛ_ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Γᴹ} t idᵛ (symω (equivalence-says Aᴷ Bᴷ))


    map-from : Whole-tm (with-con Γᴹ) (equivalence-of Aᴷ Bᴷ) → Whole-tm (with-con Γᴹ) (arrow-of Aᴷ Bᴷ)
    map-from t = map-ofᵛ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) (with-kan Bᴷ) t
  private
    F : Tyᴹ Γᴹ i (Arrow A B)
    F = Arrowᴹ Aᴷ Bᴷ
    A′ : Tyᴹ (Γᴹ ▷ᴹ F) i (A [ p ]T)
    A′ = Aᴷ [ pᴹ {Aᴹ = F} ]Tᴹ
    B′ : Tyᴹ (Γᴹ ▷ᴹ F) i (B [ p ]T)
    B′ = Bᴷ [ pᴹ {Aᴹ = F} ]Tᴹ

    itself : Tmᴹ (Γᴹ ▷ᴹ F) (Arrowᴹ A′ B′) (q refl)
    itself = qᴹ {Aᴹ = F} {Arrowᴹ A′ B′} (whole-is (Arrow[]ᴹ {Tᴹ = Aᴷ} {Bᴷ} {pᴹ {Aᴹ = F}}))

  opaque
    unfolding pair-of

    first-of : {X : Whole-ty (with-con Γᴹ) i} (P : Whole-ty (with-con (Γᴹ ▷ᴹ F)) i) → Whole-tm (with-con Γᴹ) X → X ≡ω pair-of F P → Whole-tm (with-con Γᴹ) (with-ty F)
    first-of P t e = part₁ᵛ {Γᵛ = with-con Γᴹ} {A = with-ty F} {P} t e refl
  opaque
    unfolding first-of part₁ᵛ map-ofᴹ

    map-first : {e : Tm Γ (Equivalence A B)} (eᴹ : Tmᴹ Γᴹ (Equivalenceᴹ Aᴷ Bᴷ) e) (k : with-ty (Equivalenceᴹ Aᴷ Bᴷ) ≡ω pair-of F (with-ty (Provenᴹ A′ B′ itself))) → both _ (map-ofᴹ {Tᴹ = Aᴷ} {Bᴷ} eᴹ) ≡ω first-of (with-ty (Provenᴹ A′ B′ itself)) (both e eᴹ) k
    map-first eᴹ k = refl
  opaque
    unfolding proven-of as-arrow the-arrow

    second-of : Whole-ty (with-con (Γᴹ ▷ᴹ F)) i
    second-of = second-ᴷ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) (with-kan Bᴷ)

    second-is : proven-of A′ B′ itself (as-arrow A′ B′ (both _ itself)) ≡ω second-of
    second-is = symω (proof-type {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) (with-kan Bᴷ))

  opaque
    unfolding first-of map-from second-of as-arrow the-arrow map-toᵛ

    from-first : (P : Whole-ty (with-con (Γᴹ ▷ᴹ F)) i) (t : Whole-tm (with-con Γᴹ) (with-ty (Equivalenceᴹ Aᴷ Bᴷ))) (k : with-ty (Equivalenceᴹ Aᴷ Bᴷ) ≡ω pair-of F P) → P ≡ω second-of → as-arrow Aᴷ Bᴷ (first-of P t k) ≡ω map-from (as-equivalence t)
    from-first P t k h = same-first {Γᵛ = with-con Γᴹ} {A = with-ty F} {P} {second-ᴷ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) (with-kan Bᴷ)} t k (symω (equivalence-says Aᴷ Bᴷ)) (Equivalenceᴷ-is {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) (with-kan Bᴷ)) refl h

  map-says-from : {e : Tm Γ (Equivalence A B)} (eᴹ : Tmᴹ Γᴹ (Equivalenceᴹ Aᴷ Bᴷ) e) → as-arrow Aᴷ Bᴷ (both _ (map-ofᴹ {Tᴹ = Aᴷ} {Bᴷ} eᴹ)) ≡ω map-from (as-equivalence (both e eᴹ))
  map-says-from eᴹ = transω (congω (as-arrow Aᴷ Bᴷ) (map-first eᴹ k)) (from-first (with-ty (Provenᴹ A′ B′ itself)) (both _ eᴹ) k (transω (proven-says A′ B′ itself) second-is))
    where
    k : with-ty (Equivalenceᴹ Aᴷ Bᴷ) ≡ω pair-of F (with-ty (Provenᴹ A′ B′ itself))
    k = transω (equivalence-parts-are Aᴷ Bᴷ) (pair-says F (Provenᴹ A′ B′ itself))
