import Cubes.Decisions

module Valued.EquivalenceTypes (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Terms.Equivalences
open import Valued.Contexts Variables
open import Valued.Functions Variables
open import Valued.Pairs Variables
open import Valued.Paths Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.Ends Variables decisions
open import Valued.PathType Variables decisions
open import Valued.PairType Variables decisions
open import Valued.FunctionType Variables decisions
open import Valued.Equivalences Variables decisions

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

fibres-below : (T B : Kan Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B)) → Kan (Γᵛ ▷ᵛ type-of B) i
fibres-below T B f = Fibreᴷ (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (f [ pᵛ ]ᵛ refl) (qᵛ refl)

fibres-below-type : (T B : Kan Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))) → type-of (fibres-below T B f) ≡ω fibre-below (type-of T) (type-of B) f
fibres-below-type T B f = fibre-type (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (f [ pᵛ ]ᵛ refl) (qᵛ refl)

proven-as-function : (T B : Kan Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))) → type-of (Provenᴷ T B f) ≡ω Πᵛ (type-of B) (type-of (Singleᴷ (fibres-below T B f)))
proven-as-function T B f = congω type-of (Provenᴷ-is T B f)

opaque
  unfolding Provenʳ

  proven-by : (T B : Tyᵛ Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ T B)) {Z : Tyᵛ Γᵛ i} {X Y : Tyᵛ (Γᵛ ▷ᵛ B) i} → Z ≡ω Πᵛ B X → X ≡ω Singleʳ Y → Y ≡ω fibre-below T B f → Z ≡ω Provenʳ T B f
  proven-by T B f refl refl refl = refl

proven-type : (T B : Kan Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))) → type-of (Provenᴷ T B f) ≡ω Provenʳ (type-of T) (type-of B) f
proven-type T B f = proven-by (type-of T) (type-of B) f (proven-as-function T B f) (single-type (fibres-below T B f)) (fibres-below-type T B f)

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
