module Cubes.KanUniverse (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Kan
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables

-- What is said about a type over a cube, together with how its elements move
record Whole (Ψ : Cube) (i : Nat) (A : Ty (cube Ψ) i) : Set (lsuc (lev i)) where
  constructor whole-type
  field
    says-of : Local Ψ i A
    moves-of : Moves says-of
    keeps-of : Keeps moves-of
open Whole public

same-whole : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {m n : Moves L} (k : Keeps m) (k' : Keeps n) → m ≡ n → whole-type L m k ≡ whole-type L n k'
same-whole k k' refl = refl

_∥ʷ_ : {Ψ Φ : Cube} {A : Ty (cube Ψ) i} → Whole Ψ i A → (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)
W ∥ʷ ρ = whole-type (says-of W ∥ ρ) (moves-of W ∥ᴷ ρ) (λ Φ δ → keeps-of W Φ (ρ ∘ δ))

Uʳ : {Γᴹ : Conᴹ Γ} (i : Nat) → Tyᴹ Γᴹ (suc i) (U i)
Uʳ i = ty (λ Ψ γ x a → Whole Ψ i (El a)) (λ Ψ γ x a W Φ ρ → W ∥ʷ ρ) (λ _ _ _ _ _ → refl) (λ _ _ _ _ _ _ _ _ _ → refl)

codeʷ : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴷ Γᴹ i A → Tmᴹ Γᴹ (Uʳ i) (code A refl)
codeʷ Aᴷ = tm (λ Ψ γ x → whole-type (here (raw Aᴷ) x) (moves Aᴷ Ψ γ x) (keeps Aᴷ Ψ γ x)) (λ Ψ γ x Φ ρ → same-whole (λ Φ' δ → keeps Aᴷ Ψ γ x Φ' (ρ ∘ δ)) (keeps Aᴷ Φ (γ ∘ ρ) (x ∣ ρ)) (moves-shift Aᴷ Ψ γ x Φ ρ))

module _ {Ψ : Cube} (A : Ty (cube Ψ) i) where
  -- What holds after every replacement, when what is said there is only equal to what is said here
  gathered : (W : ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)) → (∀ Φ ρ Φ' (ρ' : Φ' ⇒ Φ) → W Φ ρ ∥ʷ ρ' ≡ W Φ' (ρ ∘ ρ')) → Local Ψ i A
  gathered W e = local (λ Φ ρ → holds (says-of (W Φ ρ)) Φ id)
      (λ Φ ρ u uᴹ Φ' ρ' → over u (e Φ ρ Φ' ρ') (shift (says-of (W Φ ρ)) Φ id u uᴹ Φ' ρ'))
      (λ Φ ρ u uᴹ → shift-id (says-of (W Φ ρ)) Φ id u uᴹ)
      (λ Φ ρ u uᴹ Φ' ρ' Φ'' ρ'' → twice Φ ρ u uᴹ Φ' ρ' Φ'' ρ'' (e Φ ρ Φ' ρ') (e Φ' (ρ ∘ ρ') Φ'' ρ'') (e Φ ρ Φ'' (ρ' ∘ ρ'')))
    where
    over : ∀ {Φ Φ'} {ρ : Φ ⇒ Ψ} {ρ' : Φ' ⇒ Φ} (u : Tm (cube Φ) (A [ ρ ]T)) {V : Whole Φ' i (A [ ρ ∘ ρ' ]T)} → W Φ ρ ∥ʷ ρ' ≡ V → holds (says-of (W Φ ρ)) Φ' ρ' (u [ ρ' ] refl) →
      holds (says-of V) Φ' id (u [ ρ' ] refl)
    over {Φ' = Φ'} {ρ' = ρ'} u e v = carry₀ (λ L _ → holds L Φ' id (u [ ρ' ] refl)) v (cong says-of e)
    twice : ∀ Φ ρ u uᴹ Φ' (ρ' : Φ' ⇒ Φ) Φ'' (ρ'' : Φ'' ⇒ Φ') {V : Whole Φ' i (A [ ρ ∘ ρ' ]T)} {V' : Whole Φ'' i (A [ ρ ∘ ρ' ∘ ρ'' ]T)} (a : W Φ ρ ∥ʷ ρ' ≡ V) (b : V ∥ʷ ρ'' ≡ V')
      (c : W Φ ρ ∥ʷ (ρ' ∘ ρ'') ≡ V') →
      carry₀ (λ L _ → holds L Φ'' id (u [ ρ' ∘ ρ'' ] refl)) (shift (says-of V) Φ' id (u [ ρ' ] refl) (over u a (shift (says-of (W Φ ρ)) Φ id u uᴹ Φ' ρ')) Φ'' ρ'') (cong says-of b)
        ≡ over u c (shift (says-of (W Φ ρ)) Φ id u uᴹ Φ'' (ρ' ∘ ρ''))
    twice Φ ρ u uᴹ Φ' ρ' Φ'' ρ'' refl refl c = shift-∘ (says-of (W Φ ρ)) Φ id u uᴹ Φ' ρ' Φ'' ρ''

module _ {Ψ : Cube} (A : Ty (cube Ψ) i) where
  Fits : (∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)) → Prop
  Fits W = ∀ Φ ρ Φ' (ρ' : Φ' ⇒ Φ) → W Φ ρ ∥ʷ ρ' ≡ W Φ' (ρ ∘ ρ')

  from-one : (W : ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)) → Fits W → (λ Φ ρ → W Ψ id ∥ʷ ρ) ≡ W
  from-one W e = pointwise λ Φ → pointwise λ ρ → e Ψ id Φ ρ

  -- Such types are what is said after the replacements of a single one, so elements move in the same way.
  by-one : (P : (W : ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)) → Fits W → Prop) → ((W : Whole Ψ i A) (e : Fits (λ Φ ρ → W ∥ʷ ρ)) → P (λ Φ ρ → W ∥ʷ ρ) e) → ∀ W e → P W e
  by-one P h W e = follow (from-one W e) e
    where
    follow : ∀ {V} → (λ Φ ρ → W Ψ id ∥ʷ ρ) ≡ V → (e : Fits V) → P V e
    follow refl e = h (W Ψ id) e

  gathered-moves : (W : ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)) (e : Fits W) → Moves (gathered A W e)
  gathered-moves W e = carry₀ {A = ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)} (λ W _ → (e : Fits W) → Moves (gathered A W e)) (λ _ → moves-of (W Ψ id)) (from-one W e) e

  gathered-keeps : (W : ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)) (e : Fits W) → Keeps (gathered-moves W e)
  gathered-keeps = by-one (λ W e → Keeps (gathered-moves W e)) (λ W e → keeps-of W)

  gathered-whole : (W : ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)) (e : Fits W) → whole-type (gathered A W e) (gathered-moves W e) (gathered-keeps W e) ≡ W Ψ id
  gathered-whole = by-one (λ W e → whole-type (gathered A W e) (gathered-moves W e) (gathered-keeps W e) ≡ W Ψ id) (λ W e → refl)

gathered-moves-shift : {Ψ : Cube} (A : Ty (cube Ψ) i) (W : ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (A [ ρ ]T)) (e : Fits A W) → ∀ Φ (ρ : Φ ⇒ Ψ) →
  gathered-moves A W e ∥ᴷ ρ ≡ gathered-moves (A [ ρ ]T) (λ Φ' ρ' → W Φ' (ρ ∘ ρ')) (λ Φ' ρ' → e Φ' (ρ ∘ ρ'))
gathered-moves-shift A = by-one A (λ W e → ∀ Φ (ρ : Φ ⇒ _) → gathered-moves A W e ∥ᴷ ρ ≡ gathered-moves (A [ ρ ]T) (λ Φ' ρ' → W Φ' (ρ ∘ ρ')) (λ Φ' ρ' → e Φ' (ρ ∘ ρ'))) (λ W e Φ ρ → refl)

ty-equal : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {R : Tyᴹ Γᴹ i A} {m n : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Moves (here R x)} {a : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) → m Ψ γ x ∥ᴷ ρ ≡ m Φ (γ ∘ ρ) (x ∣ ρ)} {b : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) → n Ψ γ x ∥ᴷ ρ ≡ n Φ (γ ∘ ρ) (x ∣ ρ)} {c : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Keeps (m Ψ γ x)} {d : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Keeps (n Ψ γ x)} → (∀ Ψ γ (x : Elem Γᴹ Ψ γ) → m Ψ γ x ≡ n Ψ γ x) →
  _≡ω_ {A = Tyᴷ Γᴹ i A} (ty R m a c) (ty R n b d)
ty-equal {Γᴹ = Γᴹ} {R = R} {a = a} {b} {c} {d} e = build (pointwise-ω λ Ψ → pointwise-ω λ γ → pointwiseω λ x → e Ψ γ x) a b c d
  where
  build : {m n : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Moves (here R x)} → m ≡ω n → (a : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) → m Ψ γ x ∥ᴷ ρ ≡ m Φ (γ ∘ ρ) (x ∣ ρ)) (b : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) → n Ψ γ x ∥ᴷ ρ ≡ n Φ (γ ∘ ρ) (x ∣ ρ)) (c : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Keeps (m Ψ γ x)) (d : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Keeps (n Ψ γ x)) → _≡ω_ {A = Tyᴷ Γᴹ _ _} (ty R m a c) (ty R n b d)
  build refl a b c d = refl

module _ {Γᴹ : Conᴹ Γ} {a : Tm Γ (U i)} (aᴹ : Tmᴹ Γᴹ (Uʳ i) a) where
  types : ∀ {Ψ γ} (x : Elem Γᴹ Ψ γ) → ∀ Φ (ρ : Φ ⇒ Ψ) → Whole Φ i (El (a [ γ ∘ ρ ] refl))
  types {Ψ} {γ} x Φ ρ = value aᴹ Φ (γ ∘ ρ) (x ∣ ρ)

  fits : ∀ {Ψ γ} (x : Elem Γᴹ Ψ γ) → Fits (El (a [ γ ] refl)) (types x)
  fits {Ψ} {γ} x Φ ρ Φ' ρ' = value-shift aᴹ Φ (γ ∘ ρ) (x ∣ ρ) Φ' ρ'

  Elʷ : Tyᴷ Γᴹ i (El a)
  raw Elʷ = ty (λ Ψ γ x → holds (gathered (El (a [ γ ] refl)) (types x) (fits x)) Ψ id) (λ Ψ γ x → shift (gathered (El (a [ γ ] refl)) (types x) (fits x)) Ψ id)
    (λ Ψ γ x → shift-id (gathered (El (a [ γ ] refl)) (types x) (fits x)) Ψ id) (λ Ψ γ x → shift-∘ (gathered (El (a [ γ ] refl)) (types x) (fits x)) Ψ id)
  moves Elʷ Ψ γ x = gathered-moves (El (a [ γ ] refl)) (types x) (fits x)
  moves-shift Elʷ Ψ γ x Φ ρ = gathered-moves-shift (El (a [ γ ] refl)) (types x) (fits x) Φ ρ
  keeps Elʷ Ψ γ x = gathered-keeps (El (a [ γ ] refl)) (types x) (fits x)

El-code : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) → Elʷ (codeʷ Aᴷ) ≡ω Aᴷ
El-code {i = i} {A = A} Aᴷ = ty-equal λ Ψ γ x → alone (gathered-whole (A [ γ ]T) (types (codeʷ Aᴷ) x) (fits (codeʷ Aᴷ) x))
  where
  alone : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {m n : Moves L} {k : Keeps m} {k' : Keeps n} → whole-type L m k ≡ whole-type L n k' → m ≡ n
  alone {L = L} {m} {k = k} e = found e refl
    where
    found : ∀ {W} → whole-type L m k ≡ W → (e : says-of W ≡ L) → m ≡ carry₀ (λ L _ → Moves L) (moves-of W) e
    found refl e = refl

code-El : {Γᴹ : Conᴹ Γ} {a : Tm Γ (U i)} (aᴹ : Tmᴹ Γᴹ (Uʳ i) a) → codeʷ (Elʷ aᴹ) ≡ω aᴹ
code-El {a = a} aᴹ = tm-equal _ _ λ Ψ γ x → gathered-whole (El (a [ γ ] refl)) (types aᴹ x) (fits aᴹ x)
