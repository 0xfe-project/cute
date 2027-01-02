import Cubes.Decisions

module Valued.UniverseLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables 
open import Valued.Cubes Variables
open import Valued.Operations Variables
open import Valued.Packing Variables
open import Valued.Codes Variables
open import Cubes.NumberMoves Variables decisions using (Always)
open import Valued.Gluings Variables decisions
open import Valued.Carrying Variables decisions
open import Valued.GluedTypes Variables decisions

open import Valued.Terms Variables
open import Valued.Kept Variables decisions
open import Valued.Packed Variables decisions
open import Valued.Computed Variables decisions
open import Valued.UniverseType Variables decisions
open import Cubes.Kan Variables using (Moves)

opaque
  unfolding Uᴷ

  universe-moves : movesᵛ (Uᴷ {yoᵛ Ψ} i) ≡ moves-from universe-operations
  universe-moves {Ψ} {i} = moves-pack (packed (Uᵛ i) (λ Ψ σ → moves-from universe-operations) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ h → refl))
-- Nothing happens to types that are carried along a universe.
transp-Uᵛ : (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵛ (Uᴷ {Γᵛ ▷Iᵛ} i) r) (t : Tmᵛ Γᵛ (Uᵛ i)) → transpᵛ (Uᴷ i) r c t refl ≡ω t
transp-Uᵛ {i = i} r c t = equal-over-cubes _ _ (transp-U r (syn-unchanging {A = Uᴷ i} {r} c) ⌊ t ⌋ᵗ refl) λ Ψ σ →
  transp-by (Uᴷ {yoᵛ (Ψ +)} i) universe-operations universe-moves Ψ id (r [ ⌊ σ ⌋ˢ ]I) (λ _ _ _ → record {}) (moved-types {A = Uᴷ i} {r} c σ) (t [ σ ]ᵛ refl)
-- A composition of types is the composition as a type of its own.
comp-Uᵛ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Uᵛ i)) (a : Tmᵛ Γᵛ (Uᵛ i)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) →
  compᵛ (Uᴷ i) {r} {s} c u a b refl ≡ω joinᵁ r {s} c u a b
comp-Uᵛ {i = i} {r = r} {s} c u a b = equal-over-cubes _ _ (sym (joinᵁ-syn r {s} c u a b (same-terms b))) λ Ψ σ →
  transω (comp-by (Uᴷ {yoᵛ Ψ} i) universe-operations universe-moves id {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b))
    (symω (joinᵁ-moved r {s} c u a b σ (moved-terms (_↑Fᵛ {r = r} σ) b)))

-- The same for a type that is equal to the universe
carried-in-U : {K : Kan (Γᵛ ▷Iᵛ) (suc i)} → K ≡ω Uᴷ i → (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵛ K r) {X D : Tyᵛ Γᵛ (suc i)} → X ≡ω Uᵛ i → (t : Tmᵛ Γᵛ X) (a : type-of K [ ⟨ start ⟩Iᵛ ]ᵛᵀ ≡ω X) (d : D ≡ω type-of K [ ⟨ finish ⟩Iᵛ ]ᵛᵀ) (d' : D ≡ω X) →
  transpᵛ K r c (t [ idᵛ ]ᵛ a) d ≡ω t [ idᵛ ]ᵛ d'
carried-in-U refl r c refl t a refl d' = transp-Uᵛ r c t

composed-in-U : {K : Kan Γᵛ (suc i)} → K ≡ω Uᴷ i → {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of K [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of K)) (b : Starts K {r} {s} c u a)
  {X : Tyᵛ Γᵛ (suc i)} (e : X ≡ω type-of K) (w : Uᵛ i ≡ω type-of K [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) (w' : Uᵛ i ≡ω type-of K) (b' : Elᵛ (a [ idᵛ ]ᵛ w') [ pFᵛ {r = r} ]ᴷᵛ ≡ω Elᵛ (u [ idᵛ ]ᵛ w) [ sides-startᵛ {r = r} {s} c ]ᴷᵛ) (e' : X ≡ω Uᵛ i) →
  compᵛ K {r} {s} c u a b e ≡ω codeᵛ (Compositionᴷ r {s} c (Elᵛ (u [ idᵛ ]ᵛ w)) (Elᵛ (a [ idᵛ ]ᵛ w')) b') [ idᵛ ]ᵛ e'
composed-in-U refl {r} {s} c u a b refl w w' b' e' = comp-Uᵛ {r = r} {s} c u a b

-- The same with other names for codes and for compositions of types
composed-in-U-as : {K : Kan Γᵛ (suc i)} → K ≡ω Uᴷ i → {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of K [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of K)) (b : Starts K {r} {s} c u a)
  {X : Tyᵛ Γᵛ (suc i)} (e : X ≡ω type-of K) (w : Uᵛ i ≡ω type-of K [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) (w' : Uᵛ i ≡ω type-of K) (e' : X ≡ω Uᵛ i) (t : Kan Γᵛ i → Tmᵛ Γᵛ X) → (∀ A → t A ≡ω codeᵛ A [ idᵛ ]ᵛ e') →
  (k : (A : Kan (Γᵛ ▷Iᵛ ▷Fᵛ s) i) (B : Kan Γᵛ i) → B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {s} c ]ᴷᵛ → Kan Γᵛ i) → (∀ A B b → k A B b ≡ω Compositionᴷ r {s} c A B b) →
  {A : Kan (Γᵛ ▷Iᵛ ▷Fᵛ s) i} {B : Kan Γᵛ i} → A ≡ω Elᵛ (u [ idᵛ ]ᵛ w) → B ≡ω Elᵛ (a [ idᵛ ]ᵛ w') → (f : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {s} c ]ᴷᵛ) → compᵛ K {r} {s} c u a b e ≡ω t (k A B f)
composed-in-U-as q {r} {s} c u a b e w w' e' t t-is k k-is refl refl f = transω (composed-in-U q {r} {s} c u a b e w w' f e') (symω (transω (t-is _) (congω (λ A → codeᵛ A [ idᵛ ]ᵛ e') (k-is _ _ f))))
