module Terms.Equivalences where

open import Equality
open import Syntax.Contexts
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths

Arrow : Ty Γ i → Ty Γ i → Ty Γ i
Arrow T B = Π T (B [ p ]T)

call : {T B : Ty Γ i} → Tm Γ (Arrow T B) → Tm Γ T → Tm Γ B
call {T = T} {B} f t = app {A = T} {B [ p ]T} f refl t refl

-- These types are only unfolded where their parts are needed, since Agda takes very long to compare them otherwise.
opaque
  -- The elements that a function takes to y, each with a path to y
  Fibre : (T B : Ty Γ i) → Tm Γ (Arrow T B) → Tm Γ B → Ty Γ i
  Fibre T B f y = Σ T (Path (B [ p ∘ pI ]T) (call {T = T [ p ]T} {B [ p ]T} (f [ p ] refl) (q refl)) (y [ p ] refl))

  Fibre-is : (T B : Ty Γ i) (f : Tm Γ (Arrow T B)) (y : Tm Γ B) → Fibre T B f y ≡ Σ T (Path (B [ p ∘ pI ]T) (call {T = T [ p ]T} {B [ p ]T} (f [ p ] refl) (q refl)) (y [ p ] refl))
  Fibre-is T B f y = refl

  Fibre[] : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {σ : Sub Δ Γ} → Fibre T B f y [ σ ]T ≡ Fibre (T [ σ ]T) (B [ σ ]T) (f [ σ ] refl) (y [ σ ] refl)
  Fibre[] = refl
{-# REWRITE Fibre[] #-}

opaque
  -- A type has one element, up to paths.
  Single : Ty Γ i → Ty Γ i
  Single F = Σ F (Π (F [ p ]T) (Path (F [ p ∘ p ∘ pI ]T) (q refl [ p ] refl) (q refl)))

  Single-is : (F : Ty Γ i) → Single F ≡ Σ F (Π (F [ p ]T) (Path (F [ p ∘ p ∘ pI ]T) (q refl [ p ] refl) (q refl)))
  Single-is F = refl

  Single[] : {F : Ty Γ i} {σ : Sub Δ Γ} → Single F [ σ ]T ≡ Single (F [ σ ]T)
  Single[] = refl
{-# REWRITE Single[] #-}

opaque
  -- A function is an equivalence if there is one element that it takes to y, for every y.
  Proven : (T B : Ty Γ i) → Tm Γ (Arrow T B) → Ty Γ i
  Proven T B f = Π B (Single (Fibre (T [ p ]T) (B [ p ]T) (f [ p ] refl) (q refl)))

  Proven-is : (T B : Ty Γ i) (f : Tm Γ (Arrow T B)) → Proven T B f ≡ Π B (Single (Fibre (T [ p ]T) (B [ p ]T) (f [ p ] refl) (q refl)))
  Proven-is T B f = refl

  Proven[] : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {σ : Sub Δ Γ} → Proven T B f [ σ ]T ≡ Proven (T [ σ ]T) (B [ σ ]T) (f [ σ ] refl)
  Proven[] = refl
{-# REWRITE Proven[] #-}

opaque
  Equivalence : Ty Γ i → Ty Γ i → Ty Γ i
  Equivalence T B = Σ (Arrow T B) (Proven (T [ p ]T) (B [ p ]T) (q refl))

  Equivalence-is : (T B : Ty Γ i) → Equivalence T B ≡ Σ (Arrow T B) (Proven (T [ p ]T) (B [ p ]T) (q refl))
  Equivalence-is T B = refl

  Equivalence[] : {T B : Ty Γ i} {σ : Sub Δ Γ} → Equivalence T B [ σ ]T ≡ Equivalence (T [ σ ]T) (B [ σ ]T)
  Equivalence[] = refl
{-# REWRITE Equivalence[] #-}

-- The function of an equivalence, and the proof that it is one. They are only unfolded where that is needed.
opaque
  map-to : {T B X : Ty Γ i} → Tm Γ (Equivalence T B) → X ≡ Arrow T B → Tm Γ X
  map-to {T = T} {B} e d = part₁ {A = Arrow T B} {Proven (T [ p ]T) (B [ p ]T) (q refl)} e (Equivalence-is T B) d

  map-to[] : {T B X : Ty Γ i} {e : Tm Γ (Equivalence T B)} {d : X ≡ Arrow T B} {σ : Sub Δ Γ} {Y : Ty Δ i} {d' : Y ≡ X [ σ ]T} →
    map-to {T = T} {B} e d [ σ ] d' ≡ map-to {T = T [ σ ]T} {B [ σ ]T} (e [ σ ] refl) (trans d' (cong (_[ σ ]T) d))
  map-to[] = refl
{-# REWRITE map-to[] #-}

map-of : {T B : Ty Γ i} → Tm Γ (Equivalence T B) → Tm Γ (Arrow T B)
map-of {T = T} {B} e = map-to {T = T} {B} e refl

opaque
  unfolding map-to

  proof-to : {T B X : Ty Γ i} (e : Tm Γ (Equivalence T B)) → X ≡ Proven T B (map-of e) → Tm Γ X
  proof-to {T = T} {B} e d = part₂ {A = Arrow T B} {Proven (T [ p ]T) (B [ p ]T) (q refl)} e (Equivalence-is T B) d

  proof-to[] : {T B X : Ty Γ i} {e : Tm Γ (Equivalence T B)} {d : X ≡ Proven T B (map-of e)} {σ : Sub Δ Γ} {Y : Ty Δ i} {d' : Y ≡ X [ σ ]T} →
    proof-to {T = T} {B} e d [ σ ] d' ≡ proof-to {T = T [ σ ]T} {B [ σ ]T} (e [ σ ] refl) (trans d' (cong (_[ σ ]T) d))
  proof-to[] = refl
{-# REWRITE proof-to[] #-}

proof-of : {T B : Ty Γ i} (e : Tm Γ (Equivalence T B)) → Tm Γ (Proven T B (map-of e))
proof-of {T = T} {B} e = proof-to {T = T} {B} e refl
