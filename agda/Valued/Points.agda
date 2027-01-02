import Cubes.Decisions

module Valued.Points (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Covered Variables decisions
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Faces Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.KanReached Variables using (tm-same; valued; kind-at)
open import Cubes.KanArrows Variables using (yo; yo-self; to-yo)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.Cubes Variables
open import Valued.Covering Variables decisions

-- An element of a context over a cube, as a substitution
opaque
  unfolding onᵛ

  Elemᵛ : (Γ : Conᵛ) (Ψ : Cube) → Sub (cube Ψ) ⌊ Γ ⌋ → Setω
  Elemᵛ Γ Ψ γ = Elem (Whole-con.val Γ) Ψ γ

opaque
  unfolding Elemᵛ

  fromᵛ : {Ψ : Cube} {γ : Sub (cube Ψ) ⌊ Γᵛ ⌋} → Elemᵛ Γᵛ Ψ γ → Subᵛ (yoᵛ Ψ) Γᵛ
  fromᵛ {γ = γ} x = both γ (to-yo x)

  syn-from : {Ψ : Cube} {γ : Sub (cube Ψ) ⌊ Γᵛ ⌋} {x : Elemᵛ Γᵛ Ψ γ} → ⌊ fromᵛ x ⌋ˢ ≡ γ
  syn-from = refl
{-# REWRITE syn-from #-}

opaque
  unfolding fromᵛ _[_]ᴷᵛ

  -- Types are equal if they are equal as terms of the language and over every cube.
  kans-equal : {A B : Kan Γᵛ i} → ⌊ type-of A ⌋ᵀ ≡ ⌊ type-of B ⌋ᵀ → (∀ Ψ (γ : Sub (cube Ψ) ⌊ Γᵛ ⌋) (x : Elemᵛ Γᵛ Ψ γ) → A [ fromᵛ x ]ᴷᵛ ≡ω B [ fromᵛ x ]ᴷᵛ) → A ≡ω B
  kans-equal {A = A} {B} e h = kan-whole (types-equal (Whole-kan.val A) (Whole-kan.val B) e λ Ψ γ x → here-same (h Ψ γ x))
    where
    here-same : ∀ {Ψ i} {A B : Whole-kan (both (cube Ψ) (yo Ψ)) i} → A ≡ω B → known-at (_ , Whole-kan.val A) (yo-self id) ≡ known-at (_ , Whole-kan.val B) (yo-self id)
    here-same refl = refl

module _ {A : Kan Γᵛ i} where
  second-equal : {B C : Kan (Γᵛ ▷ᵛ type-of A) i} → familyᵛ A B ≡ω familyᵛ A C → B ≡ω C
  second-equal refl = refl

second-plain : {A : Ty Γ i} {B C : Ty (Γ ▷ A) i} → family A B ≡ family A C → B ≡ C
second-plain refl = refl

families-equal : {F G : Familyᵛ Γᵛ i} → plain-family F ≡ plain-family G → (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γᵛ) → F [ σ ]ᶠ ≡ω G [ σ ]ᶠ) → F ≡ω G
families-equal {F = familyᵛ A B} {familyᵛ A' B'} e h = then-second (kans-equal (cong dom e) λ Ψ γ x → congω domᵛ (h Ψ (fromᵛ x))) B' e h
  where
  then-second : ∀ {A'} → A ≡ω A' → ∀ B' → plain-family (familyᵛ A B) ≡ plain-family (familyᵛ A' B') → (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) _) → familyᵛ A B [ σ ]ᶠ ≡ω familyᵛ A' B' [ σ ]ᶠ) → familyᵛ A B ≡ω familyᵛ A' B'
  then-second refl B' e h = congω (familyᵛ A) (kans-equal {A = B} {B'} (second-plain e) λ Ψ γ y →
    congω (_[ ⟨ qᵛ refl [ fromᵛ y ]ᵛ refl ⟩ᵛ ]ᴷᵛ) (second-equal {A = A [ pᵛ ∘ᵛ fromᵛ y ]ᴷᵛ} (h Ψ (pᵛ ∘ᵛ fromᵛ y))))

-- A line of dependent types stays the same where r is reached if it does so over every cube.
Same-lineᵛ : Familyᵛ (yoᵛ Ψ) i → ∀ Φ → (Φ +) ⇒ Ψ → Prop
Same-lineᵛ F Φ ρ = F [ onᵛ {yoᵛ (Φ +)} ρ ]ᶠ ≡ω F [ onᵛ {yoᵛ (Φ +)} (ρ ∘ ⟨ start ⟩I ∘ pI) ]ᶠ

plain-same : {F G : Familyᵛ Γᵛ i} → F ≡ω G → plain-family F ≡ plain-family G
plain-same refl = refl

same-lines : (F : Familyᵛ (yoᵛ Ψ) i) (ρ : (Φ +) ⇒ Ψ) (r : Int (cube Φ)) → (∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Same-lineᵛ F Φ' (ρ ∘ (δ ↑I))) →
  Unchangingᶠ (F [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᶠ) r
same-lines {Φ = Φ} F ρ r h = families-equal
  (unchanging-points Φ r (plain-family F [ ρ ]₂) λ Φ' δ f → plain-same {F = F [ onᵛ {yoᵛ (Φ' +)} (ρ ∘ (δ ↑I)) ]ᶠ} {F [ onᵛ {yoᵛ (Φ' +)} (ρ ∘ (δ ↑I) ∘ ⟨ start ⟩I ∘ pI) ]ᶠ} (h Φ' δ f))
  λ Φ' σ → congω (_[ onᵛ {yoᵛ Φ'} {Φ' +} ⟨ qI [ ⌊ σ ⌋ˢ ]I ⟩I ]ᶠ) (h Φ' (pF ∘ pI ∘ ⌊ σ ⌋ˢ) (cong (_[ pI ∘ ⌊ σ ⌋ˢ ]I) on-face))

opaque
  unfolding fromᵛ _[_]ᵛ_ type-of

  -- Terms are equal if they are equal as terms of the language and over every cube.
  terms-equal : {A : Tyᵛ Γᵛ i} {t u : Tmᵛ Γᵛ A} → ⌊ t ⌋ᵗ ≡ ⌊ u ⌋ᵗ → (∀ Ψ (γ : Sub (cube Ψ) ⌊ Γᵛ ⌋) (x : Elemᵛ Γᵛ Ψ γ) → t [ fromᵛ x ]ᵛ refl ≡ω u [ fromᵛ x ]ᵛ refl) → t ≡ω u
  terms-equal {A = A} {t} {u} e h = whole-tm (tm-same {Aᴹ = Whole-ty.val A} (Whole-tm.val t) (Whole-tm.val u) e λ Ψ γ x → here-same (h Ψ γ x))
    where
    here-same : ∀ {Ψ i} {A : Whole-ty (both (cube Ψ) (yo Ψ)) i} {t u : Whole-tm (both (cube Ψ) (yo Ψ)) A} → t ≡ω u →
      valued (kind-at (Whole-ty.val A) (yo-self id)) (Whole-tm.syn t) (value (Whole-tm.val t) Ψ id (yo-self id)) ≡ valued (kind-at (Whole-ty.val A) (yo-self id)) (Whole-tm.syn u) (value (Whole-tm.val u) Ψ id (yo-self id))
    here-same refl = refl
