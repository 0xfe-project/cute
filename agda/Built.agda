module Built (Variables : Prop) where

open import Equality
open import Syntax
open import Cubes Variables using (cube-model)
open import Decided Variables using (decisions)
open import Cubes.Base Variables using (Elem; Tyᶜ; _∣_; Local; here)
open import Cubes.Cube Variables
open import Cubes.Forms
open import Cubes.Kan Variables using (Moves; form)
open import Cubes.KanTypes Variables using (moves; raw)
open import Cubes.Decisions Variables using (Decisions; ⊥ᵖ)
open import Moving.Elements Variables using (places)
open import Induction
open import Moving.Base Variables using (Conᴹ; Tyᴹ; Tmᴹ; _▷ᴹ_; _▷Iᴹ; _[_]Tᴹ; oneI; startᴹ; finishᴹ)
open import Moving.Whole Variables using (with-con)
open import Moving.Said Variables using (plain; said-as)
open import Moving.Functions Variables decisions using (whole-Π; whole-Π-says; Π-with)
open import Moving.Pairs Variables decisions using (whole-Σ; whole-Σ-says; Σ-with)
open import Moving.Paths Variables decisions using (whole-Path; whole-Path-says; Path-with)
open import Moving.Universes Variables decisions using (whole-U; whole-U-says; U-with; whole-Up; whole-Up-says; Up-with)
open import Moving.Marked Variables decisions using (whole-Marked; whole-Marked-says; Marked-with)
open import Valued.Contexts Variables using (Whole-ty; both)
open import Valued.Moves Variables using (Whole-kan)
open import Valued.Packing Variables using (pack)
open import Valued.FunctionType Variables decisions using (Πᴷ)
open import Valued.PairType Variables decisions using (Σᴷ)
open import Valued.PathType Variables decisions using (Pathᴷ)
open import Valued.UniverseType Variables decisions using (Uᴷ)
open import Valued.RaisedType Variables decisions using (Upᴷ)
open import Valued.MarkedType Variables decisions using (Markedᴷ)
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
  unfolding whole-Π whole-Σ whole-Path whole-U whole-Up whole-Marked Πᴷ Σᴷ Pathᴷ Uᴷ Upᴷ Markedᴷ pack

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

  whole-Up-build : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) → ∀ Ψ γ x → build (Whole-kan.val (whole-Up Aᴷ)) Ψ γ x ≡ raised (A [ γ ]T)
  whole-Up-build Aᴷ Ψ γ x = refl

  whole-Marked-build : ∀ m {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) → ∀ Ψ γ x → build (Whole-kan.val (whole-Marked m Aᴷ)) Ψ γ x ≡ marked m (A [ γ ]T)
  whole-Marked-build m Aᴷ Ψ γ x = refl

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

form-Up : {A : Ty (cube Ψ) i} → form-of (Up A) ≡ raised A
form-Up {Ψ = Ψ} {A = A} = trans (said-build _ (whole-Up (every-ty A)) (whole-Up-says _) Ψ id (places Ψ id)) (whole-Up-build (every-ty A) Ψ id (places Ψ id))

form-Marked : ∀ {m} {A : Ty (cube Ψ) i} → form-of (Marked m A) ≡ marked m A
form-Marked {Ψ = Ψ} {m = m} {A} = trans (said-build _ (whole-Marked m (every-ty A)) (whole-Marked-says _) Ψ id (places Ψ id)) (whole-Marked-build m (every-ty A) Ψ id (places Ψ id))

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

same-raised : {A A' : Ty (cube Ψ) i} → Up A ≡ Up A' → _≡_ {A = Form (cube Ψ) (suc i)} (raised A) (raised A')
same-raised = same-build form-Up form-Up

same-marked : ∀ {m m'} {A A' : Ty (cube Ψ) i} → Marked m A ≡ Marked m' A' → marked m A ≡ marked m' A'
same-marked = same-build form-Marked form-Marked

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
