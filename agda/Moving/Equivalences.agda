import Cubes.Decisions

module Moving.Equivalences (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Paths using (Path)
open import Terms.Equivalences
open import Cubes.KanTypes Variables using (raw)
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Functions Variables decisions
open import Moving.Pairs Variables decisions
open import Moving.Paths Variables decisions
open import Valued.Contexts Variables
open import Valued.Functions Variables using (Πᵛ; appᵛ)
open import Valued.Pairs Variables using (Σᵛ; part₁ᵛ)
open import Valued.Paths Variables using (Pathᵛ)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Equivalences Variables decisions
open import Valued.EquivalenceTypes Variables decisions
open import Model.Equivalences sorts substitutions contexts functions pairs paths

opaque
  unfolding type-of pᵛ

  -- The types of equivalences say the same, whether types are given alone or together with their contexts.
  arrow-of : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) → Whole-ty (with-con Γᴹ) i
  arrow-of {Γᴹ = Γᴹ} Aᴷ Bᴷ = Arrowᵛ {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) (with-ty Bᴷ)

  replaced : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} → Whole-ty (with-con Γᴹ) i → Subᴹ Δᴹ Γᴹ σ → Whole-ty (with-con Δᴹ) i
  replaced {Γᴹ = Γᴹ} {Δᴹ} A σᴹ = _[_]ᵛᵀ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} A (with-sub σᴹ)

opaque
  unfolding arrow-of Πᵛ

  arrow-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → arrow-of (Aᴷ [ σᴹ ]Tᴹ) (Bᴷ [ σᴹ ]Tᴹ) ≡ω replaced (arrow-of Aᴷ Bᴷ) σᴹ
  arrow-moved Aᴷ Bᴷ σᴹ = refl

  arrow-says : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) → with-ty (Arrowᴹ Aᴷ Bᴷ) ≡ω arrow-of Aᴷ Bᴷ
  arrow-says Aᴷ Bᴷ = refl

  as-arrow : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) → Whole-tm (with-con Γᴹ) (with-ty (Arrowᴹ Aᴷ Bᴷ)) → Whole-tm (with-con Γᴹ) (arrow-of Aᴷ Bᴷ)
  as-arrow Aᴷ Bᴷ f = f

opaque
  unfolding arrow-of

  call-of : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) → Whole-tm (with-con Γᴹ) (arrow-of Aᴷ Bᴷ) → Whole-tm (with-con Γᴹ) (with-ty Aᴷ) → Whole-tm (with-con Γᴹ) (with-ty Bᴷ)
  call-of {Γᴹ = Γᴹ} Aᴷ Bᴷ f t = callᵛ {Γᵛ = with-con Γᴹ} {T = with-ty Aᴷ} {with-ty Bᴷ} f t

opaque
  unfolding call-of as-arrow appᵛ

  call-says : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) {f : Tm Γ (Arrow A B)} (fᴹ : Tmᴹ Γᴹ (Arrowᴹ Aᴷ Bᴷ) f) {t : Tm Γ A} (tᴹ : Tmᴹ Γᴹ Aᴷ t) →
    _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Bᴷ)} (both _ (callᴹ {Tᴹ = Aᴷ} {Bᴷ} {Bᴷ} fᴹ tᴹ refl)) (call-of Aᴷ Bᴷ (as-arrow Aᴷ Bᴷ (both f fᴹ)) (both t tᴹ))
  call-says Aᴷ Bᴷ fᴹ tᴹ = refl

opaque
  unfolding arrow-of pIᵛ

  pair-of : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) → Whole-ty (with-con (Γᴹ ▷ᴹ Aᴷ)) i → Whole-ty (with-con Γᴹ) i
  pair-of {Γᴹ = Γᴹ} Aᴷ B = Σᵛ {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) B

  path-of : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) → Whole-tm (with-con Γᴹ) (with-ty (Aᴷ [ oneI startᴹ ]Tᴹ)) → Whole-tm (with-con Γᴹ) (with-ty (Aᴷ [ oneI finishᴹ ]Tᴹ)) → Whole-ty (with-con Γᴹ) i
  path-of {Γᴹ = Γᴹ} Aᴷ x y = Pathᵛ {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) x y

opaque
  unfolding pair-of Σᵛ Pathᵛ

  pair-says : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) → with-ty (Σ-with Aᴷ Bᴷ) ≡ω pair-of Aᴷ (with-ty Bᴷ)
  pair-says Aᴷ Bᴷ = refl

  path-says : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} (xᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) x) (yᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI finishᴹ ]Tᴹ) y) →
    with-ty (Path-with Aᴷ xᴹ yᴹ) ≡ω path-of Aᴷ (both x xᴹ) (both y yᴹ)
  path-says Aᴷ xᴹ yᴹ = refl

opaque
  unfolding arrow-of

  map-of-types : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) → Whole-ty (with-con (Γᴹ ▷ᴹ Aᴷ)) i → Whole-ty (with-con Γᴹ) i
  map-of-types {Γᴹ = Γᴹ} Aᴷ B = Πᵛ {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) B

opaque
  unfolding map-of-types Πᵛ

  map-says : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) → with-ty (Π-with Aᴷ Bᴷ) ≡ω map-of-types Aᴷ (with-ty Bᴷ)
  map-says Aᴷ Bᴷ = refl

opaque
  unfolding path-of pair-of call-of

  fibre-of : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) → Whole-tm (with-con Γᴹ) (arrow-of Aᴷ Bᴷ) → Whole-tm (with-con Γᴹ) (with-ty Bᴷ) → Whole-ty (with-con Γᴹ) i
  fibre-of {Γᴹ = Γᴹ} Aᴷ Bᴷ f y = Fibreʳ {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) (with-ty Bᴷ) f y

whole-is : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {X Y : Tyᴹ Γᴹ i A} → X ≡ω Y → Y is X
whole-is refl = refl

same-start : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {X : Whole-ty (with-con Γᴹ) i} {x x' : Whole-tm (with-con Γᴹ) (with-ty (Aᴷ [ oneI startᴹ ]Tᴹ))} {y : Whole-tm (with-con Γᴹ) (with-ty (Aᴷ [ oneI finishᴹ ]Tᴹ))} →
  X ≡ω path-of Aᴷ x y → x ≡ω x' → X ≡ω path-of Aᴷ x' y
same-start Aᴷ e refl = e

module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) {f : Tm Γ (Arrow A B)} (fᴹ : Tmᴹ Γᴹ (Arrowᴹ Aᴷ Bᴷ) f) {y : Tm Γ B} (yᴹ : Tmᴹ Γᴹ Bᴷ y) where
  function-below : Tmᴹ (Γᴹ ▷ᴹ Aᴷ) (Arrowᴹ (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ)) (f [ p ] refl)
  function-below = _[_]ᴹ_ {Aᴹ = Arrowᴹ Aᴷ Bᴷ} {Bᴹ = Arrowᴹ (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ)} fᴹ (pᴹ {Aᴹ = Aᴷ}) (whole-is (Arrow[]ᴹ {Tᴹ = Aᴷ} {Bᴷ} {pᴹ {Aᴹ = Aᴷ}}))

  point-below : Tmᴹ (Γᴹ ▷ᴹ Aᴷ) (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (q refl)
  point-below = qᴹ {Aᴹ = Aᴷ} {Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ} refl

  end-below : Tmᴹ (Γᴹ ▷ᴹ Aᴷ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (y [ p ] refl)
  end-below = _[_]ᴹ_ {Aᴹ = Bᴷ} {Bᴹ = Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ} yᴹ (pᴹ {Aᴹ = Aᴷ}) refl

  line : Whole-ty (with-con (Γᴹ ▷ᴹ Aᴷ)) i
  line = with-ty (fibre-lineᴹ Aᴷ Bᴷ fᴹ yᴹ)

  line-says : line ≡ω path-of (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ∘ᴹ pIᴹ ]Tᴹ) (call-of (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (as-arrow (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (both _ function-below)) (both _ point-below)) (both _ end-below)
  line-says = same-start (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ∘ᴹ pIᴹ ]Tᴹ) (path-says (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ∘ᴹ pIᴹ ]Tᴹ) (callᴹ {Tᴹ = Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ} {Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ} {Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ} function-below point-below refl) end-below)
    (call-says (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) function-below point-below)

  opaque
    unfolding Fibreᴹ

    fibre-parts : with-ty (Fibreᴹ Aᴷ Bᴷ fᴹ yᴹ) ≡ω with-ty (Σ-with Aᴷ (fibre-lineᴹ Aᴷ Bᴷ fᴹ yᴹ))
    fibre-parts = refl

  opaque
    unfolding fibre-of

    function-under : Whole-tm (with-con (Γᴹ ▷ᴹ Aᴷ)) (arrow-of (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ))
    function-under = _[_]ᵛ_ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con (Γᴹ ▷ᴹ Aᴷ)} {A = arrow-of Aᴷ Bᴷ} (as-arrow Aᴷ Bᴷ (both f fᴹ)) (pᵛ {Γᵛ = with-con Γᴹ} {A = with-ty Aᴷ}) (arrow-moved Aᴷ Bᴷ (pᴹ {Aᴹ = Aᴷ}))

    point-under : Whole-tm (with-con (Γᴹ ▷ᴹ Aᴷ)) (with-ty (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ))
    point-under = qᵛ {Γᵛ = with-con Γᴹ} {A = with-ty Aᴷ} refl

    end-under : Whole-tm (with-con (Γᴹ ▷ᴹ Aᴷ)) (with-ty (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ))
    end-under = _[_]ᵛ_ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con (Γᴹ ▷ᴹ Aᴷ)} {A = with-ty Bᴷ} (both y yᴹ) (pᵛ {Γᵛ = with-con Γᴹ} {A = with-ty Aᴷ}) refl

  opaque
    unfolding function-under as-arrow

    function-moved : as-arrow (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (both _ function-below) ≡ω function-under
    function-moved = refl

    point-moved : both _ point-below ≡ω point-under
    point-moved = refl

    end-moved : both _ end-below ≡ω end-under
    end-moved = refl

  opaque
    unfolding function-under

    line-under : Whole-ty (with-con (Γᴹ ▷ᴹ Aᴷ)) i
    line-under = fibre-line {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) (with-ty Bᴷ) (as-arrow Aᴷ Bᴷ (both f fᴹ)) (both y yᴹ)

    call-under : Whole-tm (with-con (Γᴹ ▷ᴹ Aᴷ)) (with-ty (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ))
    call-under = callᵛ {Γᵛ = with-con (Γᴹ ▷ᴹ Aᴷ)} {T = _[_]ᵛᵀ {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) pᵛ} {_[_]ᵛᵀ {Γᵛ = with-con Γᴹ} (with-ty Bᴷ) pᵛ} (_[_]ᵛ_ {Γᵛ = with-con Γᴹ} {A = arrow-of Aᴷ Bᴷ} (as-arrow Aᴷ Bᴷ (both f fᴹ)) pᵛ (arrow-moved Aᴷ Bᴷ (pᴹ {Aᴹ = Aᴷ}))) (qᵛ refl)

    call-whole : call-of (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) function-under point-under ≡ω call-under
    call-whole = refl

    line-whole : path-of (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ∘ᴹ pIᴹ ]Tᴹ) call-under end-under ≡ω line-under
    line-whole = refl

    fibre-whole : pair-of Aᴷ line-under ≡ω fibre-of Aᴷ Bᴷ (as-arrow Aᴷ Bᴷ (both f fᴹ)) (both y yᴹ)
    fibre-whole = refl

  fibre-says : with-ty (Fibreᴹ Aᴷ Bᴷ fᴹ yᴹ) ≡ω fibre-of Aᴷ Bᴷ (as-arrow Aᴷ Bᴷ (both f fᴹ)) (both y yᴹ)
  fibre-says = transω fibre-parts (transω (pair-says Aᴷ (fibre-lineᴹ Aᴷ Bᴷ fᴹ yᴹ)) (transω (congω (pair-of Aᴷ) (transω line-says lines)) fibre-whole))
    where
    B′ = Bᴷ [ pᴹ {Aᴹ = Aᴷ} ∘ᴹ pIᴹ ]Tᴹ
    parts : {c c' : Whole-tm (with-con (Γᴹ ▷ᴹ Aᴷ)) (arrow-of (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ))} {a a' : Whole-tm (with-con (Γᴹ ▷ᴹ Aᴷ)) (with-ty (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ))} {e e' : Whole-tm (with-con (Γᴹ ▷ᴹ Aᴷ)) (with-ty (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ))} →
      c ≡ω c' → a ≡ω a' → e ≡ω e' → path-of B′ (call-of (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) c a) e ≡ω path-of B′ (call-of (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) c' a') e'
    parts refl refl refl = refl
    lines : path-of B′ (call-of (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (as-arrow (Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (Bᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ) (both _ function-below)) (both _ point-below)) (both _ end-below) ≡ω line-under
    lines = transω (parts function-moved point-moved end-moved) (transω (congω (λ c → path-of B′ c end-under) call-whole) line-whole)

opaque
  unfolding pair-of map-of-types path-of

  single-of : {Γ : Con} {Γᴹ : Conᴹ Γ} → Whole-ty (with-con Γᴹ) i → Whole-ty (with-con Γᴹ) i
  single-of {Γᴹ = Γᴹ} X = Singleʳ {Γᵛ = with-con Γᴹ} X

module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) where
  private
    A′ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i (A [ p ]T)
    A′ = Aᴷ [ pᴹ {Aᴹ = Aᴷ} ]Tᴹ
    A″ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ ▷ᴹ A′) i (A [ p ∘ p ]T)
    A″ = A′ [ pᴹ {Aᴹ = A′} ]Tᴹ

    first : Tmᴹ (Γᴹ ▷ᴹ Aᴷ ▷ᴹ A′) A″ (q refl [ p ] refl)
    first = _[_]ᴹ_ {Aᴹ = A′} {Bᴹ = A″} (qᴹ {Aᴹ = Aᴷ} {A′} refl) (pᴹ {Aᴹ = A′}) refl

    second : Tmᴹ (Γᴹ ▷ᴹ Aᴷ ▷ᴹ A′) A″ (q refl)
    second = qᴹ {Aᴹ = A′} {A″} refl

  path-between : with-ty (single-pathᴹ Aᴷ) ≡ω path-of (A″ [ pIᴹ ]Tᴹ) (both _ first) (both _ second)
  path-between = path-says (A″ [ pIᴹ ]Tᴹ) first second

  opaque
    unfolding single-of

    path-under : Whole-ty (with-con (Γᴹ ▷ᴹ Aᴷ ▷ᴹ A′)) i
    path-under = single-path {Γᵛ = with-con Γᴹ} (with-ty Aᴷ)

    path-whole : path-of (A″ [ pIᴹ ]Tᴹ) (both _ first) (both _ second) ≡ω path-under
    path-whole = refl

    single-whole : pair-of Aᴷ (map-of-types A′ path-under) ≡ω single-of (with-ty Aᴷ)
    single-whole = refl

  opaque
    unfolding Singleᴹ

    single-parts : with-ty (Singleᴹ Aᴷ) ≡ω with-ty (Σ-with Aᴷ (Π-with A′ (single-pathᴹ Aᴷ)))
    single-parts = refl

  single-says : with-ty (Singleᴹ Aᴷ) ≡ω single-of (with-ty Aᴷ)
  single-says = transω single-parts (transω (pair-says Aᴷ (Π-with A′ (single-pathᴹ Aᴷ))) (transω (congω (pair-of Aᴷ) (transω (map-says A′ (single-pathᴹ Aᴷ)) (congω (map-of-types A′) (transω path-between path-whole)))) single-whole))

module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) {f : Tm Γ (Arrow A B)} (fᴹ : Tmᴹ Γᴹ (Arrowᴹ Aᴷ Bᴷ) f) where
  private
    A′ : Tyᴹ (Γᴹ ▷ᴹ Bᴷ) i (A [ p ]T)
    A′ = Aᴷ [ pᴹ {Aᴹ = Bᴷ} ]Tᴹ
    B′ : Tyᴹ (Γᴹ ▷ᴹ Bᴷ) i (B [ p ]T)
    B′ = Bᴷ [ pᴹ {Aᴹ = Bᴷ} ]Tᴹ

    function-there : Tmᴹ (Γᴹ ▷ᴹ Bᴷ) (Arrowᴹ A′ B′) (f [ p ] refl)
    function-there = _[_]ᴹ_ {Aᴹ = Arrowᴹ Aᴷ Bᴷ} {Bᴹ = Arrowᴹ A′ B′} fᴹ (pᴹ {Aᴹ = Bᴷ}) (whole-is (Arrow[]ᴹ {Tᴹ = Aᴷ} {Bᴷ} {pᴹ {Aᴹ = Bᴷ}}))

    end-there : Tmᴹ (Γᴹ ▷ᴹ Bᴷ) B′ (q refl)
    end-there = qᴹ {Aᴹ = Bᴷ} {B′} refl

  opaque
    unfolding single-of fibre-of map-of-types

    proven-of : Whole-tm (with-con Γᴹ) (arrow-of Aᴷ Bᴷ) → Whole-ty (with-con Γᴹ) i
    proven-of f = Provenʳ {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) (with-ty Bᴷ) f

    function-over : Whole-tm (with-con Γᴹ) (arrow-of Aᴷ Bᴷ) → Whole-tm (with-con (Γᴹ ▷ᴹ Bᴷ)) (arrow-of A′ B′)
    function-over f = _[_]ᵛ_ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con (Γᴹ ▷ᴹ Bᴷ)} {A = arrow-of Aᴷ Bᴷ} f (pᵛ {Γᵛ = with-con Γᴹ} {A = with-ty Bᴷ}) (arrow-moved Aᴷ Bᴷ (pᴹ {Aᴹ = Bᴷ}))

    end-over : Whole-tm (with-con (Γᴹ ▷ᴹ Bᴷ)) (with-ty B′)
    end-over = qᵛ {Γᵛ = with-con Γᴹ} {A = with-ty Bᴷ} refl

    fibre-over : Whole-tm (with-con Γᴹ) (arrow-of Aᴷ Bᴷ) → Whole-ty (with-con (Γᴹ ▷ᴹ Bᴷ)) i
    fibre-over f = fibre-below {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) (with-ty Bᴷ) f

    fibre-over-is : fibre-of A′ B′ (function-over (as-arrow Aᴷ Bᴷ (both f fᴹ))) end-over ≡ω fibre-over (as-arrow Aᴷ Bᴷ (both f fᴹ))
    fibre-over-is = refl

    proven-over : {X : Whole-ty (with-con (Γᴹ ▷ᴹ Bᴷ)) i} → X ≡ω fibre-over (as-arrow Aᴷ Bᴷ (both f fᴹ)) → map-of-types Bᴷ (single-of X) ≡ω proven-of (as-arrow Aᴷ Bᴷ (both f fᴹ))
    proven-over {X} e = proven-from {Γᵛ = with-con Γᴹ} (with-ty Aᴷ) (with-ty Bᴷ) (as-arrow Aᴷ Bᴷ (both f fᴹ)) {X} e

  opaque
    unfolding function-over as-arrow

    function-over-is : as-arrow A′ B′ (both _ function-there) ≡ω function-over (as-arrow Aᴷ Bᴷ (both f fᴹ))
    function-over-is = refl

    end-over-is : both _ end-there ≡ω end-over
    end-over-is = refl

  proven-whole : map-of-types Bᴷ (single-of (fibre-of A′ B′ (as-arrow A′ B′ (both _ function-there)) (both _ end-there))) ≡ω proven-of (as-arrow Aᴷ Bᴷ (both f fᴹ))
  proven-whole = proven-over (transω (same-fibre function-over-is end-over-is) fibre-over-is)
    where
    same-fibre : {c c' : Whole-tm (with-con (Γᴹ ▷ᴹ Bᴷ)) (arrow-of A′ B′)} {e e' : Whole-tm (with-con (Γᴹ ▷ᴹ Bᴷ)) (with-ty B′)} → c ≡ω c' → e ≡ω e' → fibre-of A′ B′ c e ≡ω fibre-of A′ B′ c' e'
    same-fibre refl refl = refl

  opaque
    unfolding Provenᴹ

    proven-parts : with-ty (Provenᴹ Aᴷ Bᴷ fᴹ) ≡ω with-ty (Π-with Bᴷ (Singleᴹ (Fibreᴹ A′ B′ function-there end-there)))
    proven-parts = refl

  proven-says : with-ty (Provenᴹ Aᴷ Bᴷ fᴹ) ≡ω proven-of (as-arrow Aᴷ Bᴷ (both f fᴹ))
  proven-says = transω proven-parts (transω (map-says Bᴷ (Singleᴹ (Fibreᴹ A′ B′ function-there end-there)))
    (transω (congω (map-of-types Bᴷ) (transω (single-says (Fibreᴹ A′ B′ function-there end-there)) (congω single-of (fibre-says A′ B′ function-there end-there)))) proven-whole))

opaque
  unfolding pair-of

  Equivalence-with : {Γᴹ : Conᴹ Γ} → Whole-ty (with-con Γᴹ) i → Whole-ty (with-con Γᴹ) i → Whole-ty (with-con Γᴹ) i
  Equivalence-with {Γᴹ = Γᴹ} A B = Equivalenceʳ {Γᵛ = with-con Γᴹ} A B

module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Γᴹ i B) where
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
    unfolding Equivalenceᴹ

    equivalence-parts-are : with-ty (Equivalenceᴹ Aᴷ Bᴷ) ≡ω with-ty (Σ-with F (Provenᴹ A′ B′ itself))
    equivalence-parts-are = refl

  opaque
    unfolding Equivalence-with

    equivalence-of : Whole-ty (with-con Γᴹ) i
    equivalence-of = type-of (Equivalenceᴷ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) (with-kan Bᴷ))

    equivalence-of-is : Equivalence-with {Γᴹ = Γᴹ} (with-ty Aᴷ) (with-ty Bᴷ) ≡ω equivalence-of
    equivalence-of-is = symω (equivalence-type {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) (with-kan Bᴷ))

  opaque
    unfolding proven-of Equivalence-with as-arrow the-arrow

    equivalence-whole : pair-of F (proven-of A′ B′ itself (as-arrow A′ B′ (both _ itself))) ≡ω Equivalence-with {Γᴹ = Γᴹ} (with-ty Aᴷ) (with-ty Bᴷ)
    equivalence-whole = refl

  equivalence-says : with-ty (Equivalenceᴹ Aᴷ Bᴷ) ≡ω equivalence-of
  equivalence-says = transω equivalence-parts-are (transω (pair-says F (Provenᴹ A′ B′ itself)) (transω (congω (pair-of F) (proven-says A′ B′ itself)) (transω equivalence-whole equivalence-of-is)))
