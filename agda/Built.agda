module Built where

open import Equality
open import Syntax
open import Cubes using (cube-model)
open import Decided using (decisions)
open import Cubes.Base using (Elem; Tyᶜ; _∣_; Local; here)
open import Cubes.Cube
open import Cubes.Forms
open import Cubes.Kan using (Moves; form)
open import Cubes.KanTypes using (moves; raw)
open import Cubes.Decisions using (Decisions; ⊥ᵖ)
open import Canonical using (places)
open import Induction
open import Moving.Base using (Conᴹ; Tyᴹ; Tmᴹ; _▷ᴹ_; _▷Iᴹ; _[_]Tᴹ; oneI; startᴹ; finishᴹ)
open import Moving.Whole using (with-con)
open import Moving.Said using (plain; said-as)
open import Moving.Functions decisions using (whole-Π; whole-Π-says; Π-with)
open import Moving.Pairs decisions using (whole-Σ; whole-Σ-says; Σ-with)
open import Moving.Paths decisions using (whole-Path; whole-Path-says; Path-with)
open import Moving.Universes decisions using (whole-U; whole-U-says; U-with)
open import Valued.Contexts using (Whole-ty; both)
open import Valued.Moves using (Whole-kan)
open import Valued.Packing using (pack)
open import Valued.FunctionType decisions using (Πᴷ)
open import Valued.PairType decisions using (Σᴷ)
open import Valued.PathType decisions using (Pathᴷ)
open import Valued.UniverseType decisions using (Uᴷ)
open Hold cube-model using (every-con; every-ty)
open Decisions decisions using (same-on-face)

private variable
  Ψ : Cube

-- How a type of the model is built
build : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → ∀ Ψ (γ : Sub (cube Ψ) Γ) → Elem Γᴹ Ψ γ → Form (cube Ψ) i
build Aᴷ Ψ γ x = form (moves Aᴷ Ψ γ x) Ψ id

said-build : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (R : Tyᶜ Γᴹ i A) (X : Whole-kan (with-con Γᴹ) i) (e : plain X ≡ω both A R) → ∀ Ψ γ x →
  build (said-as R X e) Ψ γ x ≡ build (Whole-kan.val X) Ψ γ x
said-build R X refl Ψ γ x = refl

opaque
  unfolding whole-Π whole-Σ whole-Path whole-U Πᴷ Σᴷ Pathᴷ Uᴷ pack

  whole-Π-build : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) → ∀ Ψ γ x →
    build (Whole-kan.val (whole-Π Aᴷ Bᴷ)) Ψ γ x ≡ functions (A [ γ ]T) (B [ γ ↑ ]T)
  whole-Π-build Aᴷ Bᴷ Ψ γ x = refl

  whole-Σ-build : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ (Γᴹ ▷ᴹ Aᴷ) i B) → ∀ Ψ γ x →
    build (Whole-kan.val (whole-Σ Aᴷ Bᴷ)) Ψ γ x ≡ pairs (A [ γ ]T) (B [ γ ↑ ]T)
  whole-Σ-build Aᴷ Bᴷ Ψ γ x = refl

  whole-Path-build : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A)
    (sᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) s) (eᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI finishᴹ ]Tᴹ) e) → ∀ Ψ γ x →
    build (Whole-kan.val (whole-Path Aᴷ sᴹ eᴹ)) Ψ γ x ≡ paths (A [ γ ↑I ]T) (s [ γ ] refl) (e [ γ ] refl)
  whole-Path-build Aᴷ sᴹ eᴹ Ψ γ x = refl

  whole-U-build : (Γᴹ : Conᴹ Γ) (i : Nat) → ∀ Ψ γ x → build (Whole-kan.val (whole-U Γᴹ i)) Ψ γ x ≡ universe
  whole-U-build Γᴹ i Ψ γ x = refl

-- How a type that depends on nothing but places is built
form-of : Ty (cube Ψ) i → Form (cube Ψ) i
form-of {Ψ = Ψ} A = build (every-ty A) Ψ id (places Ψ id)

form-Π : {A : Ty (cube Ψ) i} {B : Ty (cube Ψ ▷ A) i} → form-of (Π A B) ≡ functions A B
form-Π {Ψ = Ψ} {A = A} {B} = trans (said-build _ (whole-Π (every-ty A) (every-ty B)) (whole-Π-says _ _) Ψ id (places Ψ id)) (whole-Π-build (every-ty A) (every-ty B) Ψ id (places Ψ id))

form-Σ : {A : Ty (cube Ψ) i} {B : Ty (cube Ψ ▷ A) i} → form-of (Σ A B) ≡ pairs A B
form-Σ {Ψ = Ψ} {A = A} {B} = trans (said-build _ (whole-Σ (every-ty A) (every-ty B)) (whole-Σ-says _ _) Ψ id (places Ψ id)) (whole-Σ-build (every-ty A) (every-ty B) Ψ id (places Ψ id))

form-Path : {A : Ty (cube Ψ ▷I) i} {s : Tm (cube Ψ) (A [ ⟨ start ⟩I ]T)} {e : Tm (cube Ψ) (A [ ⟨ finish ⟩I ]T)} → form-of (Path A s e) ≡ paths A s e
form-Path {Ψ = Ψ} {A = A} {s} {e} = trans (said-build _ (whole-Path (every-ty A) _ _) (whole-Path-says _ _ _) Ψ id (places Ψ id)) (whole-Path-build (every-ty A) _ _ Ψ id (places Ψ id))

form-U : form-of {Ψ = Ψ} (U i) ≡ universe
form-U {Ψ = Ψ} {i} = trans (said-build _ (whole-U _ i) (whole-U-says _ i) Ψ id (places Ψ id)) (whole-U-build _ i Ψ id (places Ψ id))

-- Two types that are equal are built in the same way from the same parts.
same-build : {A B : Ty (cube Ψ) i} {f g : Form (cube Ψ) i} → form-of A ≡ f → form-of B ≡ g → A ≡ B → f ≡ g
same-build a b refl = trans (sym a) b

same-functions : {A A' : Ty (cube Ψ) i} {B : Ty (cube Ψ ▷ A) i} {B' : Ty (cube Ψ ▷ A') i} → Π A B ≡ Π A' B' → functions A B ≡ functions A' B'
same-functions = same-build form-Π form-Π

same-pairs : {A A' : Ty (cube Ψ) i} {B : Ty (cube Ψ ▷ A) i} {B' : Ty (cube Ψ ▷ A') i} → Σ A B ≡ Σ A' B' → pairs A B ≡ pairs A' B'
same-pairs = same-build form-Σ form-Σ

same-paths : {A A' : Ty (cube Ψ ▷I) i} {s : Tm (cube Ψ) (A [ ⟨ start ⟩I ]T)} {e : Tm (cube Ψ) (A [ ⟨ finish ⟩I ]T)} {s' : Tm (cube Ψ) (A' [ ⟨ start ⟩I ]T)}
  {e' : Tm (cube Ψ) (A' [ ⟨ finish ⟩I ]T)} → Path A s e ≡ Path A' s' e' → paths A s e ≡ paths A' s' e'
same-paths = same-build form-Path form-Path

universe-no-functions : {A : Ty (cube Ψ) (suc i)} {B : Ty (cube Ψ ▷ A) (suc i)} → U i ≡ Π A B → ⊥ᵖ
universe-no-functions e = differ (same-build form-U form-Π e)
  where
  differ : ∀ {Γ i} {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → universe ≡ functions A B → ⊥ᵖ
  differ ()

universe-no-pairs : {A : Ty (cube Ψ) (suc i)} {B : Ty (cube Ψ ▷ A) (suc i)} → U i ≡ Σ A B → ⊥ᵖ
universe-no-pairs e = differ (same-build form-U form-Σ e)
  where
  differ : ∀ {Γ i} {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → universe ≡ pairs A B → ⊥ᵖ
  differ ()

universe-no-paths : {A : Ty (cube Ψ ▷I) (suc i)} {s : Tm (cube Ψ) (A [ ⟨ start ⟩I ]T)} {e : Tm (cube Ψ) (A [ ⟨ finish ⟩I ]T)} → U i ≡ Path A s e → ⊥ᵖ
universe-no-paths e = differ (same-build form-U form-Path e)
  where
  differ : ∀ {Γ i} {A : Ty (Γ ▷I) (suc i)} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → universe ≡ paths A s e → ⊥ᵖ
  differ ()
