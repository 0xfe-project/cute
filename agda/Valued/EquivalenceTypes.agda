open import Cubes.Decisions

module Valued.EquivalenceTypes (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Terms.Equivalences
open import Valued.Contexts
open import Valued.Functions
open import Valued.Pairs
open import Valued.Paths
open import Valued.Moves
open import Valued.Families
open import Valued.Ends decisions
open import Valued.PathType decisions
open import Valued.PairType decisions
open import Valued.FunctionType decisions
open import Valued.Equivalences decisions

-- The types that equivalences are made of, for types whose operations are left out
fibre-line : (T B : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ T B) → Tmᵛ Γᵛ B → Tyᵛ (Γᵛ ▷ᵛ T) i
fibre-line T B f y = Pathᵛ (B [ pᵛ ∘ᵛ pIᵛ ]ᵛᵀ) (callᵛ {T = T [ pᵛ ]ᵛᵀ} {B [ pᵛ ]ᵛᵀ} (f [ pᵛ ]ᵛ refl) (qᵛ refl)) (y [ pᵛ ]ᵛ refl)

Fibreʳ : (T B : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ T B) → Tmᵛ Γᵛ B → Tyᵛ Γᵛ i
Fibreʳ T B f y = Σᵛ T (fibre-line T B f y)

single-path : (F : Tyᵛ Γᵛ i) → Tyᵛ (Γᵛ ▷ᵛ F ▷ᵛ F [ pᵛ ]ᵛᵀ) i
single-path F = Pathᵛ (F [ pᵛ ∘ᵛ pᵛ ∘ᵛ pIᵛ ]ᵛᵀ) (qᵛ refl [ pᵛ ]ᵛ refl) (qᵛ refl)

Singleʳ : Tyᵛ Γᵛ i → Tyᵛ Γᵛ i
Singleʳ F = Σᵛ F (Πᵛ (F [ pᵛ ]ᵛᵀ) (single-path F))

fibre-below : (T B : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ T B) → Tyᵛ (Γᵛ ▷ᵛ B) i
fibre-below T B f = Fibreʳ (T [ pᵛ ]ᵛᵀ) (B [ pᵛ ]ᵛᵀ) (f [ pᵛ ]ᵛ refl) (qᵛ refl)

opaque
  Provenʳ : (T B : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ T B) → Tyᵛ Γᵛ i
  Provenʳ T B f = Πᵛ B (Singleʳ (fibre-below T B f))

  proven-from : (T B : Tyᵛ Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ T B)) {X : Tyᵛ (Γᵛ ▷ᵛ B) i} → X ≡ω fibre-below T B f → Πᵛ B (Singleʳ X) ≡ω Provenʳ T B f
  proven-from T B f refl = refl

fibre-type : (T B : Kan Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))) (y : Tmᵛ Γᵛ (type-of B)) → type-of (Fibreᴷ T B f y) ≡ω Fibreʳ (type-of T) (type-of B) f y
fibre-type T B f y = congω type-of (Fibreᴷ-is T B f y)

single-type : (F : Kan Γᵛ i) → type-of (Singleᴷ F) ≡ω Singleʳ (type-of F)
single-type F = congω type-of (Singleᴷ-is F)

opaque
  unfolding Provenʳ

  proven-type : (T B : Kan Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))) → type-of (Provenᴷ T B f) ≡ω Provenʳ (type-of T) (type-of B) f
  proven-type T B f = transω (congω type-of (Provenᴷ-is T B f)) (congω (Πᵛ (type-of B)) (transω (single-type (Fibreᴷ (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (f [ pᵛ ]ᵛ refl) (qᵛ refl)))
    (congω Singleʳ (fibre-type (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (f [ pᵛ ]ᵛ refl) (qᵛ refl)))))

same-second : (A : Tyᵛ Γᵛ i) {P Q : Tyᵛ (Γᵛ ▷ᵛ A) i} {X : Tyᵛ Γᵛ i} → X ≡ω Σᵛ A P → P ≡ω Q → X ≡ω Σᵛ A Q
same-second A refl refl = refl

opaque
  the-arrow : (T B : Tyᵛ Γᵛ i) → Tmᵛ (Γᵛ ▷ᵛ Arrowᵛ T B) (Arrowᵛ (T [ pᵛ ]ᵛᵀ) (B [ pᵛ ]ᵛᵀ))
  the-arrow T B = qᵛ {A = Arrowᵛ T B} refl

second-ʳ : (T B : Tyᵛ Γᵛ i) → Tyᵛ (Γᵛ ▷ᵛ Arrowᵛ T B) i
second-ʳ T B = Provenʳ (T [ pᵛ ]ᵛᵀ) (B [ pᵛ ]ᵛᵀ) (the-arrow T B)

second-ᴷ : (T B : Kan Γᵛ i) → Tyᵛ (Γᵛ ▷ᵛ Arrowᵛ (type-of T) (type-of B)) i
second-ᴷ T B = type-of (Provenᴷ (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (the-arrow (type-of T) (type-of B)))

proof-type : (T B : Kan Γᵛ i) → second-ᴷ T B ≡ω second-ʳ (type-of T) (type-of B)
proof-type T B = proven-type (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (the-arrow (type-of T) (type-of B))

Equivalenceʳ : Tyᵛ Γᵛ i → Tyᵛ Γᵛ i → Tyᵛ Γᵛ i
Equivalenceʳ T B = Σᵛ (Arrowᵛ T B) (second-ʳ T B)

opaque
  unfolding the-arrow

  equivalence-parts : (T B : Kan Γᵛ i) → type-of (Equivalenceᴷ T B) ≡ω Σᵛ (Arrowᵛ (type-of T) (type-of B)) (second-ᴷ T B)
  equivalence-parts T B = Equivalenceᴷ-is T B

equivalence-type : (T B : Kan Γᵛ i) → type-of (Equivalenceᴷ T B) ≡ω Equivalenceʳ (type-of T) (type-of B)
equivalence-type T B = same-second (Arrowᵛ (type-of T) (type-of B)) (equivalence-parts T B) (proof-type T B)
