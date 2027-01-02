import Cubes.Decisions

module Valued.UniverseType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Kan
open import Terms.Gluing
open import Syntax.Glued
open import Cubes.Base Variables
open import Cubes.Forms
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (sides-startᵛ; sides-finishᵛ; moved-terms)
open import Valued.Cubes Variables
open import Valued.Operations Variables
open import Valued.Packing Variables
open import Valued.Codes Variables
open import Cubes.NumberMoves Variables decisions using (Always)
open import Valued.Gluings Variables decisions
open import Valued.Carrying Variables decisions
open import Valued.GluedTypes Variables decisions
open import Valued.PartlyKnown Variables using (Partlyᵛ; partlyᵛ)
open import Valued.UnknownKan Variables decisions using (Unknownᴷ; Unknownᴷ-type; Unknownᴷ-moved; Unknownᴷ-reached)

elements-same : {a b : Tmᵛ Γᵛ (Uᵛ i)} → a ≡ω b → Elᵛ a ≡ω Elᵛ b
elements-same refl = refl

-- The gluing of a composition of types without its values
plain-composed : {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {q : Int (⌊ Γ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) →
  ⌊ composed-byᵛ r {q} d A B b ⌋ᴳ ≡ composed-by r {q} d ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ (plain-kind b)
plain-composed r d A B b = refl

-- A composition in the universe is the code of the composition of types.
module _ {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Uᵛ i)) (a : Tmᵛ Γ (Uᵛ i)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  joinᵁ : Tmᵛ Γ (Uᵛ i)
  joinᵁ = codeᵛ (Compositionᴷ r {s} c (Elᵛ u) (Elᵛ a) (elements-same b))

  joinᵁ-syn : (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joinᵁ ⌋ᵗ ≡ comp {A = U i} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
  joinᵁ-syn b' = trans (cong (λ g → code (Glued g) refl) (plain-composed r {s} c (Elᵛ u) (Elᵛ a) (elements-same b))) (sym (comp-U {r = r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl))

  joinᵁ-reached : (f : r ≡ finish) → joinᵁ ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joinᵁ-reached f = congω codeᵛ (Compositionᴷ-reached {Δ = Γ} r {s} c (Elᵛ u) (Elᵛ a) (elements-same b) f)

joinᵁ-moved : (r : Int ⌊ Γᵛ ⌋) {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Uᵛ i)) (a : Tmᵛ Γᵛ (Uᵛ i)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (σ : Subᵛ Δᵛ Γᵛ) (b' : _) →
  joinᵁ r {s} c u a b [ σ ]ᵛ refl ≡ω joinᵁ (r [ ⌊ σ ⌋ˢ ]I) {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) b'
joinᵁ-moved r {s} c u a b σ b' = congω codeᵛ (Compositionᴷ-moved r {s} c (Elᵛ u) (Elᵛ a) (elements-same b) σ)

-- A type that is known in a region is the code of the type that is known only there.
module _ (v : Variables) {Γ : Conᵛ} {i : Nat} (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Uᵛ i)) where
  partly : Partlyᵛ Γ i
  partly = partlyᵛ v K (Elᵛ u)

  completeᵁ : Tmᵛ Γ (Uᵛ i)
  completeᵁ = codeᵛ (Unknownᴷ partly)

  completeᵁ-syn : ⌊ completeᵁ ⌋ᵗ ≡ ⌊ u ⌋ᵗ
  completeᵁ-syn = refl

  completeᵁ-reached : (f : Everywhere K) → completeᵁ ≡ω u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl
  completeᵁ-reached f = congω codeᵛ (Unknownᴷ-reached partly f)

completeᵁ-moved : (v : Variables) (K : Regionᵛ Γᵛ) (u : Tmᵛ (Γᵛ ▷Rᵛ K) (Uᵛ i)) (σ : Subᵛ Δᵛ Γᵛ) →
  completeᵁ v K u [ σ ]ᵛ refl ≡ω completeᵁ v (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl)
completeᵁ-moved v K u σ = congω codeᵛ (Unknownᴷ-moved (partly v K u) σ)

universe-operations : ∀ {Ψ i} → Operations {Ψ} (Uᵛ i)
built universe-operations Φ ρ = universe
stays universe-operations _ _ = Always
stays-shift universe-operations = _
stays-const universe-operations = _
stays-type universe-operations Φ ρ e = refl
carriedᵒ universe-operations Φ ρ r h t = t
carried-syn universe-operations Φ ρ r h t c = sym (transp-U r c ⌊ t ⌋ᵗ refl)
carried-shift universe-operations Φ ρ r h t Φ' δ = refl
carried-reached universe-operations Φ ρ r h t f e = refl
joinedᵒ universe-operations Φ ρ {r} {s} c u a b = joinᵁ r {s} c u a b
joined-syn universe-operations Φ ρ {r} {s} c u a b b' = joinᵁ-syn r {s} c u a b b'
joined-shift universe-operations Φ ρ {r} {s} c u a b Φ' δ b' = joinᵁ-moved r {s} c u a b (onᵛ δ) b'
joined-reached universe-operations Φ ρ {r} {s} c u a b f = joinᵁ-reached r {s} c u a b f
completedᵒ universe-operations v Φ ρ K u = completeᵁ v K u
completed-syn universe-operations v Φ ρ K u = completeᵁ-syn v K u
completed-shift universe-operations v Φ ρ K u Φ' δ = completeᵁ-moved v K u (onᵛ δ)
completed-reached universe-operations v Φ ρ K u f = completeᵁ-reached v K u f

-- The universe, with its operations
opaque
  Uᴷ : (i : Nat) → Kan Γᵛ (suc i)
  Uᴷ i = pack (packed (Uᵛ i) (λ Ψ σ → moves-from universe-operations) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ h → refl))

  Uᴷ-type : type-of (Uᴷ {Γᵛ} i) ≡ω Uᵛ i
  Uᴷ-type = refl
  Uᴷ-[] : (i : Nat) (σ : Subᵛ Δᵛ Γᵛ) → Uᴷ i [ σ ]ᴷᵛ ≡ω Uᴷ i
  Uᴷ-[] i σ = refl
  Uᴷ[] : {σ : Subᵛ Δᵛ Γᵛ} → Uᴷ i [ σ ]ᴷᵛ ≡ω Uᴷ i
  Uᴷ[] = refl
{-# REWRITE Uᴷ-type Uᴷ[] #-}
