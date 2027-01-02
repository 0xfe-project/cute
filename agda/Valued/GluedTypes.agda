import Cubes.Decisions

module Valued.GluedTypes (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.KanTypes Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (sides-startᵛ; sides-finishᵛ)
open import Valued.Cubes Variables
open import Valued.CubeLines Variables
open import Valued.Kept Variables decisions
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedLine Variables decisions
open import Valued.GluedMoves Variables decisions
open import Valued.GluedOperations Variables decisions
open import Valued.GluedKeeps Variables decisions
open import Valued.GluedKan Variables decisions
open import Valued.Carryings Variables decisions

-- The glued type over a cube with its operations, from what it is glued from
moving-from : Sourceᵛ (yoᵛ Ψ) i → Moving Ψ i
moving-from (givenᵛ r T B e) = movingᴳ (given-byᵛ r T B e) (given-carrying r T B e)
moving-from (composedᵛ r {q} d A B b) = movingᴳ (composed-byᵛ r {q} d A B b) (composed-carrying r {q} d A B b)

same-source : {g h : Gluingᵛ Γᵛ i} → g ≡ω h → sourceᵛ g ≡ω sourceᵛ h
same-source refl = refl

same-from : {x y : Sourceᵛ (yoᵛ Ψ) i} → x ≡ω y → moving-from x ≡ moving-from y
same-from refl = refl
-- Operations that are found from what a type is glued from stay the same where that does.
determined-by : {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (C : Carryingᵛ g) → (∀ {Φ} (τ : Subᵛ (yoᵛ Φ) Γ) → movingᴳ (g [ τ ]ᴳᵛ) (C [ τ ]ᶜʸ) ≡ moving-from (sourceᵛ g [ τ ]ˢᵛ)) → Settled C
determined (settled (determined-by g C from) Ψ σ) Φ ρ s = trans (from (σ ∘ᵛ onᵛ {yoᵛ (Φ +)} ρ)) (trans (same-from (same-source s)) (sym (from (σ ∘ᵛ onᵛ {yoᵛ (Φ +)} (ρ ∘ at-start)))))

module _ {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) (T : Kan (Γ ▷Fᵛ r) i) (B : Kan Γ i) (e : Tmᵛ (Γ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ)))) where
  private
    g : Gluingᵛ Γ i
    g = given-byᵛ r T B e

  given-moved-on : ∀ {Φ} (τ : Subᵛ (yoᵛ Φ) Γ) → movingᴳ (g [ τ ]ᴳᵛ) (given-carrying r T B e [ τ ]ᶜʸ) ≡ moving-from (sourceᵛ g [ τ ]ˢᵛ)
  given-moved-on τ = refl
  given-determined : Settled (given-carrying r T B e)
  given-determined = determined-by g (given-carrying r T B e) given-moved-on
  -- The glue type of the core language, with its operations
  Glueᴷ : Kan Γ i
  Glueᴷ = Gluedᴷ g (given-carrying r T B e) given-determined
module _ {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {q : Int (⌊ Γ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) where
  private
    g : Gluingᵛ Γ i
    g = composed-byᵛ r {q} d A B b

  composed-moved-on : ∀ {Φ} (τ : Subᵛ (yoᵛ Φ) Γ) → movingᴳ (g [ τ ]ᴳᵛ) (composed-carrying r {q} d A B b [ τ ]ᶜʸ) ≡ moving-from (sourceᵛ g [ τ ]ˢᵛ)
  composed-moved-on τ = refl
  composed-determined : Settled (composed-carrying r {q} d A B b)
  composed-determined = determined-by g (composed-carrying r {q} d A B b) composed-moved-on
  -- The composition of types, with its operations
  Compositionᴷ : Kan Γ i
  Compositionᴷ = Gluedᴷ g (composed-carrying r {q} d A B b) composed-determined
module _ {Γ Δ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) (T : Kan (Γ ▷Fᵛ r) i) (B : Kan Γ i) (e : Tmᵛ (Γ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ)))) where
  -- Where the face is reached, the glue type is the type given there.
  Glueᴷ-reached : (f : r ≡ finish) → Glueᴷ r T B e ≡ω T [ _,Fᵛ_ {r = r} idᵛ f ]ᴷᵛ
  Glueᴷ-reached f = Gluedᴷ-reached (given-byᵛ r T B e) (given-carrying r T B e) (given-determined r T B e) f

  Glueᴷ-moved : (σ : Subᵛ Δ Γ) → Glueᴷ r T B e [ σ ]ᴷᵛ ≡ω Glueᴷ (r [ ⌊ σ ⌋ˢ ]I) (T [ _↑Fᵛ {r = r} σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (e [ _↑Fᵛ {r = r} σ ]ᵛ refl)
  Glueᴷ-moved σ = Gluedᴷ-moved (given-byᵛ r T B e) (given-carrying r T B e) (given-determined r T B e) σ
module _ {Γ Δ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {q : Int (⌊ Γ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) where
  -- Where the side is reached, the composition is the side at the end.
  Compositionᴷ-reached : (f : r ≡ finish) → Compositionᴷ r {q} d A B b ≡ω A [ sides-finishᵛ {r = r} {q} d f ]ᴷᵛ
  Compositionᴷ-reached f = Gluedᴷ-reached (composed-byᵛ r {q} d A B b) (composed-carrying r {q} d A B b) (composed-determined r {q} d A B b) f

  Compositionᴷ-moved : (σ : Subᵛ Δ Γ) → Compositionᴷ r {q} d A B b [ σ ]ᴷᵛ ≡ω
    Compositionᴷ (r [ ⌊ σ ⌋ˢ ]I) {q [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) d) (A [ _↑Fᵛ {r = q} (σ ↑Iᵛ) ]ᴷᵛ) (B [ σ ]ᴷᵛ) (congω (_[ _↑Fᵛ {r = r} σ ]ᴷᵛ) b)
  Compositionᴷ-moved σ = Gluedᴷ-moved (composed-byᵛ r {q} d A B b) (composed-carrying r {q} d A B b) (composed-determined r {q} d A B b) σ
