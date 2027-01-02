import Cubes.Decisions

module Valued.Equivalences (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Terms.Equivalences
open import Valued.Contexts Variables
open import Valued.Functions Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.FunctionType Variables decisions
open import Valued.PairType Variables decisions
open import Valued.PathType Variables decisions
open import Valued.Ends Variables decisions

Arrowᵛ : Tyᵛ Γᵛ i → Tyᵛ Γᵛ i → Tyᵛ Γᵛ i
Arrowᵛ T B = Πᵛ T (B [ pᵛ ]ᵛᵀ)

callᵛ : {T B : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ (Arrowᵛ T B) → Tmᵛ Γᵛ T → Tmᵛ Γᵛ B
callᵛ {T = T} {B} f t = appᵛ {A = T} {B [ pᵛ ]ᵛᵀ} f refl t refl

-- The parts that these types are made of
fibre-family : (T B : Kan Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B)) → Tmᵛ Γᵛ (type-of B) → Familyᵛ Γᵛ i
fibre-family T B f y = familyᵛ T (Pathᴷ (ends-ofᵛ (B [ pᵛ ∘ᵛ pIᵛ ]ᴷᵛ) (callᵛ {T = type-of T [ pᵛ ]ᵛᵀ} {type-of B [ pᵛ ]ᵛᵀ} (f [ pᵛ ]ᵛ refl) (qᵛ refl)) (y [ pᵛ ]ᵛ refl)))

opaque
  unfolding Fibre

  Fibreᴷ : (T B : Kan Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B)) → Tmᵛ Γᵛ (type-of B) → Kan Γᵛ i
  Fibreᴷ T B f y = Σᴷ (fibre-family T B f y)

  Fibreᴷ-is : (T B : Kan Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))) (y : Tmᵛ Γᵛ (type-of B)) → Fibreᴷ T B f y ≡ω Σᴷ (fibre-family T B f y)
  Fibreᴷ-is T B f y = refl

  syn-Fibre : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} → ⌊ type-of (Fibreᴷ T B f y) ⌋ᵀ ≡ Fibre ⌊ type-of T ⌋ᵀ ⌊ type-of B ⌋ᵀ ⌊ f ⌋ᵗ ⌊ y ⌋ᵗ
  syn-Fibre = refl

  Fibreᴷ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {σ : Subᵛ Δᵛ Γᵛ} → Fibreᴷ T B f y [ σ ]ᴷᵛ ≡ω Fibreᴷ (T [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (f [ σ ]ᵛ refl) (y [ σ ]ᵛ refl)
  Fibreᴷ[] = refl

  Fibreᵀ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {σ : Subᵛ Δᵛ Γᵛ} → type-of (Fibreᴷ T B f y) [ σ ]ᵛᵀ ≡ω type-of (Fibreᴷ (T [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (f [ σ ]ᵛ refl) (y [ σ ]ᵛ refl))
  Fibreᵀ[] = refl
{-# REWRITE syn-Fibre Fibreᴷ[] Fibreᵀ[] #-}

single-family : Kan Γᵛ i → Familyᵛ Γᵛ i
single-family F = familyᵛ F (Πᴷ (familyᵛ (F [ pᵛ ]ᴷᵛ) (Pathᴷ (ends-ofᵛ (F [ pᵛ ∘ᵛ pᵛ ∘ᵛ pIᵛ ]ᴷᵛ) (qᵛ refl [ pᵛ ]ᵛ refl) (qᵛ refl)))))

opaque
  unfolding Single

  Singleᴷ : Kan Γᵛ i → Kan Γᵛ i
  Singleᴷ F = Σᴷ (single-family F)

  Singleᴷ-is : (F : Kan Γᵛ i) → Singleᴷ F ≡ω Σᴷ (single-family F)
  Singleᴷ-is F = refl

  syn-Single : {F : Kan Γᵛ i} → ⌊ type-of (Singleᴷ F) ⌋ᵀ ≡ Single ⌊ type-of F ⌋ᵀ
  syn-Single = refl

  Singleᴷ[] : {F : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Singleᴷ F [ σ ]ᴷᵛ ≡ω Singleᴷ (F [ σ ]ᴷᵛ)
  Singleᴷ[] = refl

  Singleᵀ[] : {F : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → type-of (Singleᴷ F) [ σ ]ᵛᵀ ≡ω type-of (Singleᴷ (F [ σ ]ᴷᵛ))
  Singleᵀ[] = refl
{-# REWRITE syn-Single Singleᴷ[] Singleᵀ[] #-}

proven-family : (T B : Kan Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B)) → Familyᵛ Γᵛ i
proven-family T B f = familyᵛ B (Singleᴷ (Fibreᴷ (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (f [ pᵛ ]ᵛ refl) (qᵛ refl)))

opaque
  unfolding Proven

  Provenᴷ : (T B : Kan Γᵛ i) → Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B)) → Kan Γᵛ i
  Provenᴷ T B f = Πᴷ (proven-family T B f)

  Provenᴷ-is : (T B : Kan Γᵛ i) (f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))) → Provenᴷ T B f ≡ω Πᴷ (proven-family T B f)
  Provenᴷ-is T B f = refl

  syn-Proven : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} → ⌊ type-of (Provenᴷ T B f) ⌋ᵀ ≡ Proven ⌊ type-of T ⌋ᵀ ⌊ type-of B ⌋ᵀ ⌊ f ⌋ᵗ
  syn-Proven = refl

  Provenᴷ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {σ : Subᵛ Δᵛ Γᵛ} → Provenᴷ T B f [ σ ]ᴷᵛ ≡ω Provenᴷ (T [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (f [ σ ]ᵛ refl)
  Provenᴷ[] = refl

  Provenᵀ[] : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {σ : Subᵛ Δᵛ Γᵛ} → type-of (Provenᴷ T B f) [ σ ]ᵛᵀ ≡ω type-of (Provenᴷ (T [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (f [ σ ]ᵛ refl))
  Provenᵀ[] = refl
{-# REWRITE syn-Proven Provenᴷ[] Provenᵀ[] #-}

equivalence-family : (T B : Kan Γᵛ i) → Familyᵛ Γᵛ i
equivalence-family T B = familyᵛ (Πᴷ (familyᵛ T (B [ pᵛ ]ᴷᵛ))) (Provenᴷ (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (qᵛ refl))

opaque
  unfolding Equivalence

  Equivalenceᴷ : Kan Γᵛ i → Kan Γᵛ i → Kan Γᵛ i
  Equivalenceᴷ T B = Σᴷ (equivalence-family T B)

  Equivalenceᴷ-is : (T B : Kan Γᵛ i) → type-of (Equivalenceᴷ T B) ≡ω Σᵛ (Arrowᵛ (type-of T) (type-of B)) (type-of (Provenᴷ (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (qᵛ refl)))
  Equivalenceᴷ-is T B = refl

  syn-Equivalence : {T B : Kan Γᵛ i} → ⌊ type-of (Equivalenceᴷ T B) ⌋ᵀ ≡ Equivalence ⌊ type-of T ⌋ᵀ ⌊ type-of B ⌋ᵀ
  syn-Equivalence = refl

  Equivalenceᴷ[] : {T B : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Equivalenceᴷ T B [ σ ]ᴷᵛ ≡ω Equivalenceᴷ (T [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ)
  Equivalenceᴷ[] = refl

  Equivalenceᵀ[] : {T B : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → type-of (Equivalenceᴷ T B) [ σ ]ᵛᵀ ≡ω type-of (Equivalenceᴷ (T [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ))
  Equivalenceᵀ[] = refl
{-# REWRITE syn-Equivalence Equivalenceᴷ[] Equivalenceᵀ[] #-}

opaque
  unfolding map-to

  map-toᵛ : (T B : Kan Γᵛ i) (e : Tmᵛ Γᵛ (type-of (Equivalenceᴷ T B))) {X : Tyᵛ Γᵛ i} → X ≡ω Arrowᵛ (type-of T) (type-of B) → Tmᵛ Γᵛ X
  map-toᵛ T B e d = part₁ᵛ {A = Arrowᵛ (type-of T) (type-of B)} {type-of (Provenᴷ (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (qᵛ refl))} e (Equivalenceᴷ-is T B) d

  syn-map-to : {T B : Kan Γᵛ i} {e : Tmᵛ Γᵛ (type-of (Equivalenceᴷ T B))} {X : Tyᵛ Γᵛ i} {d : X ≡ω Arrowᵛ (type-of T) (type-of B)} →
    ⌊ map-toᵛ T B e d ⌋ᵗ ≡ map-to {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B ⌋ᵀ} ⌊ e ⌋ᵗ (same-types d)
  syn-map-to = refl

  map-to[]ᵛ : {T B : Kan Γᵛ i} {e : Tmᵛ Γᵛ (type-of (Equivalenceᴷ T B))} {X : Tyᵛ Γᵛ i} {d : X ≡ω Arrowᵛ (type-of T) (type-of B)} {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ i} {d' : Y ≡ω X [ σ ]ᵛᵀ} →
    map-toᵛ T B e d [ σ ]ᵛ d' ≡ω map-toᵛ (T [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (e [ σ ]ᵛ refl) (type-at σ d' d)
  map-to[]ᵛ {d = refl} {d' = refl} = refl
{-# REWRITE syn-map-to map-to[]ᵛ #-}

map-ofᵛ : (T B : Kan Γᵛ i) → Tmᵛ Γᵛ (type-of (Equivalenceᴷ T B)) → Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))
map-ofᵛ T B e = map-toᵛ T B e refl

opaque
  unfolding map-toᵛ proof-to

  proof-toᵛ : (T B : Kan Γᵛ i) (e : Tmᵛ Γᵛ (type-of (Equivalenceᴷ T B))) {X : Tyᵛ Γᵛ i} → X ≡ω type-of (Provenᴷ T B (map-ofᵛ T B e)) → Tmᵛ Γᵛ X
  proof-toᵛ T B e d = part₂ᵛ {A = Arrowᵛ (type-of T) (type-of B)} {type-of (Provenᴷ (T [ pᵛ ]ᴷᵛ) (B [ pᵛ ]ᴷᵛ) (qᵛ refl))} e (Equivalenceᴷ-is T B) d

  syn-proof-to : {T B : Kan Γᵛ i} {e : Tmᵛ Γᵛ (type-of (Equivalenceᴷ T B))} {X : Tyᵛ Γᵛ i} {d : X ≡ω type-of (Provenᴷ T B (map-ofᵛ T B e))} →
    ⌊ proof-toᵛ T B e d ⌋ᵗ ≡ proof-to {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B ⌋ᵀ} ⌊ e ⌋ᵗ (same-types d)
  syn-proof-to = refl

  proof-to[]ᵛ : {T B : Kan Γᵛ i} {e : Tmᵛ Γᵛ (type-of (Equivalenceᴷ T B))} {X : Tyᵛ Γᵛ i} {d : X ≡ω type-of (Provenᴷ T B (map-ofᵛ T B e))} {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ i} {d' : Y ≡ω X [ σ ]ᵛᵀ} →
    proof-toᵛ T B e d [ σ ]ᵛ d' ≡ω proof-toᵛ (T [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (e [ σ ]ᵛ refl) (type-at σ d' d)
  proof-to[]ᵛ {d = refl} {d' = refl} = refl
{-# REWRITE syn-proof-to proof-to[]ᵛ #-}

proof-ofᵛ : (T B : Kan Γᵛ i) (e : Tmᵛ Γᵛ (type-of (Equivalenceᴷ T B))) → Tmᵛ Γᵛ (type-of (Provenᴷ T B (map-ofᵛ T B e)))
proof-ofᵛ T B e = proof-toᵛ T B e refl
