module Cubes.Base where

open import Equality
open import Syntax
open import Model.Sorts
import Model.Substitutions

lev : Nat → Level
lev zero = lzero
lev (suc i) = lsuc (lev i)

-- The contexts that contain nothing but places
data Cube : Set where
  ∙ : Cube
  _+ : Cube → Cube

cube : Cube → Con
cube ∙ = ◇
cube (Ψ +) = cube Ψ ▷I

infix 4 _⇒_
_⇒_ : Cube → Cube → Set
Φ ⇒ Ψ = Sub (cube Φ) (cube Ψ)

-- What is said about the elements of a type over a cube and over everything that the cube is replaced by
record Local (Ψ : Cube) (i : Nat) (A : Ty (cube Ψ) i) : Set (lsuc (lev i)) where
  constructor local
  field
    holds : ∀ Φ (ρ : Φ ⇒ Ψ) → Tm (cube Φ) (A [ ρ ]T) → Set (lev i)
    shift : ∀ Φ (ρ : Φ ⇒ Ψ) u → holds Φ ρ u → ∀ Φ' (ρ' : Φ' ⇒ Φ) → holds Φ' (ρ ∘ ρ') (u [ ρ' ] refl)
    shift-id : ∀ Φ (ρ : Φ ⇒ Ψ) u (uᴹ : holds Φ ρ u) → shift Φ ρ u uᴹ Φ id ≡ uᴹ
    shift-∘ : ∀ Φ (ρ : Φ ⇒ Ψ) u (uᴹ : holds Φ ρ u) Φ' (ρ' : Φ' ⇒ Φ) Φ'' (ρ'' : Φ'' ⇒ Φ') →
      shift Φ' (ρ ∘ ρ') (u [ ρ' ] refl) (shift Φ ρ u uᴹ Φ' ρ') Φ'' ρ'' ≡ shift Φ ρ u uᴹ Φ'' (ρ' ∘ ρ'')
open Local public

_∥_ : {Ψ Φ : Cube} {A : Ty (cube Ψ) i} → Local Ψ i A → (ρ : Φ ⇒ Ψ) → Local Φ i (A [ ρ ]T)
holds (L ∥ ρ) Φ' ρ' = holds L Φ' (ρ ∘ ρ')
shift (L ∥ ρ) Φ' ρ' = shift L Φ' (ρ ∘ ρ')
shift-id (L ∥ ρ) Φ' ρ' = shift-id L Φ' (ρ ∘ ρ')
shift-∘ (L ∥ ρ) Φ' ρ' = shift-∘ L Φ' (ρ ∘ ρ')

-- A term for which it holds, together with everything that the term becomes.
-- Since all of them are recorded, replacing places twice is the same as replacing them once.
record Good {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) (u : Tm (cube Ψ) A) : Set (lev i) where
  constructor good
  field
    val : ∀ Φ (ρ : Φ ⇒ Ψ) → holds L Φ ρ (u [ ρ ] refl)
    val-shift : ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → shift L Φ ρ (u [ ρ ] refl) (val Φ ρ) Φ' ρ' ≡ val Φ' (ρ ∘ ρ')
open Good public

_∣ᵍ_ : {Ψ Φ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {u : Tm (cube Ψ) A} → Good L u → (ρ : Φ ⇒ Ψ) → Good (L ∥ ρ) (u [ ρ ] refl)
val (g ∣ᵍ ρ) Φ' ρ' = val g Φ' (ρ ∘ ρ')
val-shift (g ∣ᵍ ρ) Φ' ρ' = val-shift g Φ' (ρ ∘ ρ')

-- One value is enough to find the others.
spread : {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) {u : Tm (cube Ψ) A} → holds L Ψ id u → Good L u
val (spread {Ψ = Ψ} L {u} uᴹ) = shift L Ψ id u uᴹ
val-shift (spread {Ψ = Ψ} L {u} uᴹ) = shift-∘ L Ψ id u uᴹ

good-equal : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {u : Tm (cube Ψ) A} (g h : Good L u) →
  (∀ Φ (ρ : Φ ⇒ Ψ) → val g Φ ρ ≡ val h Φ ρ) → g ≡ h
good-equal {Ψ = Ψ} {L = L} {u} g h e = with-values (pointwise λ Φ → pointwise λ ρ → e Φ ρ)
  where
  with-values : val g ≡ val h → g ≡ h
  with-values e = build e (val-shift g) (val-shift h)
    where
    build : {f k : ∀ Φ (ρ : Φ ⇒ Ψ) → holds L Φ ρ (u [ ρ ] refl)} → f ≡ k → ∀ a b → _≡_ {A = Good L u} (good f a) (good k b)
    build refl a b = refl

spread-val : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {u : Tm (cube Ψ) A} (g : Good L u) → spread L (val g Ψ id) ≡ g
spread-val {Ψ = Ψ} g = good-equal _ g λ Φ ρ → val-shift g Ψ id Φ ρ

record Conᶜ (Γ : Con) : Setω₁ where
  constructor con
  field
    on : ∀ Ψ → Sub (cube Ψ) Γ → Setω
    move : ∀ Ψ (γ : Sub (cube Ψ) Γ) → on Ψ γ → ∀ Φ (ρ : Φ ⇒ Ψ) → on Φ (γ ∘ ρ)
open Conᶜ public

record Elem (Γᴹ : Conᶜ Γ) (Ψ : Cube) (γ : Sub (cube Ψ) Γ) : Setω where
  constructor elem
  field
    at : ∀ Φ (ρ : Φ ⇒ Ψ) → on Γᴹ Φ (γ ∘ ρ)
    at-move : ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → move Γᴹ Φ (γ ∘ ρ) (at Φ ρ) Φ' ρ' ≡ω at Φ' (ρ ∘ ρ')
open Elem public

_∣_ : {Γᴹ : Conᶜ Γ} {Ψ Φ : Cube} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → (ρ : Φ ⇒ Ψ) → Elem Γᴹ Φ (γ ∘ ρ)
at (x ∣ ρ) Φ' ρ' = at x Φ' (ρ ∘ ρ')
at-move (x ∣ ρ) Φ' ρ' = at-move x Φ' (ρ ∘ ρ')

elem-equal : {Γᴹ : Conᶜ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x y : Elem Γᴹ Ψ γ) → (∀ Φ (ρ : Φ ⇒ Ψ) → at x Φ ρ ≡ω at y Φ ρ) → x ≡ω y
elem-equal {Γᴹ = Γᴹ} {Ψ} {γ} x y e = build (pointwise-ω λ Φ → pointwise-ω λ ρ → e Φ ρ) (at-move x) (at-move y)
  where
  build : {f g : ∀ Φ (ρ : Φ ⇒ Ψ) → on Γᴹ Φ (γ ∘ ρ)} → f ≡ω g → ∀ a b → _≡ω_ {A = Elem Γᴹ Ψ γ} (elem f a) (elem g b)
  build refl a b = refl

record Subᶜ (Δᴹ : Conᶜ Δ) (Γᴹ : Conᶜ Γ) (σ : Sub Δ Γ) : Setω where
  constructor sub
  field
    to : ∀ Ψ γ → Elem Δᴹ Ψ γ → on Γᴹ Ψ (σ ∘ γ)
    to-move : ∀ Ψ γ (x : Elem Δᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) → move Γᴹ Ψ (σ ∘ γ) (to Ψ γ x) Φ ρ ≡ω to Φ (γ ∘ ρ) (x ∣ ρ)
open Subᶜ public

go : {Γᴹ : Conᶜ Γ} {Δᴹ : Conᶜ Δ} {σ : Sub Δ Γ} → Subᶜ Δᴹ Γᴹ σ → ∀ {Ψ} {γ : Sub (cube Ψ) Δ} → Elem Δᴹ Ψ γ → Elem Γᴹ Ψ (σ ∘ γ)
at (go σᴹ {Ψ} {γ} x) Φ ρ = to σᴹ Φ (γ ∘ ρ) (x ∣ ρ)
at-move (go σᴹ {Ψ} {γ} x) Φ ρ Φ' ρ' = to-move σᴹ Φ (γ ∘ ρ) (x ∣ ρ) Φ' ρ'

sub-equal : {Γᴹ : Conᶜ Γ} {Δᴹ : Conᶜ Δ} {σ : Sub Δ Γ} (f g : Subᶜ Δᴹ Γᴹ σ) → (∀ Ψ γ (x : Elem Δᴹ Ψ γ) → to f Ψ γ x ≡ω to g Ψ γ x) → f ≡ω g
sub-equal {Γᴹ = Γᴹ} {Δᴹ} {σ} f g e = build (pointwise-ω λ Ψ → pointwise-ω λ γ → pointwiseωω λ x → e Ψ γ x) (to-move f) (to-move g)
  where
  build : {f g : ∀ Ψ γ → Elem Δᴹ Ψ γ → on Γᴹ Ψ (σ ∘ γ)} → f ≡ω g → ∀ a b → _≡ω_ {A = Subᶜ Δᴹ Γᴹ σ} (sub f a) (sub g b)
  build refl a b = refl

record Tyᶜ (Γᴹ : Conᶜ Γ) (i : Nat) (A : Ty Γ i) : Setω where
  constructor ty
  field
    of : ∀ Ψ γ → Elem Γᴹ Ψ γ → Tm (cube Ψ) (A [ γ ]T) → Set (lev i)
    of-shift : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) u → of Ψ γ x u → ∀ Φ (ρ : Φ ⇒ Ψ) → of Φ (γ ∘ ρ) (x ∣ ρ) (u [ ρ ] refl)
    of-id : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) u (uᴹ : of Ψ γ x u) → of-shift Ψ γ x u uᴹ Ψ id ≡ uᴹ
    of-∘ : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) u (uᴹ : of Ψ γ x u) Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) →
      of-shift Φ (γ ∘ ρ) (x ∣ ρ) (u [ ρ ] refl) (of-shift Ψ γ x u uᴹ Φ ρ) Φ' ρ' ≡ of-shift Ψ γ x u uᴹ Φ' (ρ ∘ ρ')
open Tyᶜ public

here : {Γᴹ : Conᶜ Γ} {A : Ty Γ i} → Tyᶜ Γᴹ i A → ∀ {Ψ} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → Local Ψ i (A [ γ ]T)
holds (here Aᴹ {Ψ} {γ} x) Φ ρ = of Aᴹ Φ (γ ∘ ρ) (x ∣ ρ)
shift (here Aᴹ {Ψ} {γ} x) Φ ρ = of-shift Aᴹ Φ (γ ∘ ρ) (x ∣ ρ)
shift-id (here Aᴹ {Ψ} {γ} x) Φ ρ = of-id Aᴹ Φ (γ ∘ ρ) (x ∣ ρ)
shift-∘ (here Aᴹ {Ψ} {γ} x) Φ ρ = of-∘ Aᴹ Φ (γ ∘ ρ) (x ∣ ρ)

record Tmᶜ (Γᴹ : Conᶜ Γ) {A : Ty Γ i} (Aᴹ : Tyᶜ Γᴹ i A) (t : Tm Γ A) : Setω where
  constructor tm
  field
    value : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → of Aᴹ Ψ γ x (t [ γ ] refl)
    value-shift : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) →
      of-shift Aᴹ Ψ γ x (t [ γ ] refl) (value Ψ γ x) Φ ρ ≡ value Φ (γ ∘ ρ) (x ∣ ρ)
open Tmᶜ public

values : {Γᴹ : Conᶜ Γ} {A : Ty Γ i} {Aᴹ : Tyᶜ Γᴹ i A} {t : Tm Γ A} → Tmᶜ Γᴹ Aᴹ t → ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) →
  Good (here Aᴹ x) (t [ γ ] refl)
val (values tᴹ {Ψ} {γ} x) Φ ρ = value tᴹ Φ (γ ∘ ρ) (x ∣ ρ)
val-shift (values tᴹ {Ψ} {γ} x) Φ ρ = value-shift tᴹ Φ (γ ∘ ρ) (x ∣ ρ)

tm-equal : {Γᴹ : Conᶜ Γ} {A : Ty Γ i} {Aᴹ : Tyᶜ Γᴹ i A} {t : Tm Γ A} (f g : Tmᶜ Γᴹ Aᴹ t) →
  (∀ Ψ γ (x : Elem Γᴹ Ψ γ) → value f Ψ γ x ≡ value g Ψ γ x) → f ≡ω g
tm-equal {Γᴹ = Γᴹ} {Aᴹ = Aᴹ} {t} f g e = build (pointwise-ω λ Ψ → pointwise-ω λ γ → pointwiseω λ x → e Ψ γ x) (value-shift f) (value-shift g)
  where
  build : {f g : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → of Aᴹ Ψ γ x (t [ γ ] refl)} → f ≡ω g → ∀ a b → _≡ω_ {A = Tmᶜ Γᴹ Aᴹ t} (tm f a) (tm g b)
  build refl a b = refl

-- Nothing is said about places.
record Intᶜ (Γᴹ : Conᶜ Γ) (r : Int Γ) : Setω where
  constructor int

sorts : Sorts
sorts = record { Conᴹ = Conᶜ ; Subᴹ = Subᶜ ; Tyᴹ = Tyᶜ ; Tmᴹ = Tmᶜ ; Intᴹ = Intᶜ }

open Sorts sorts public
open Model.Substitutions sorts public

-- Values can be moved to an equal type.
cast : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} (e : Bᴹ is Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) u →
  of Aᴹ Ψ γ x u → of Bᴹ Ψ γ x (u [ id ] cong (_[ γ ]T) (fstω e))
cast {i = i} {Γᴹ = Γᴹ} {A} {B} {Aᴹ} {Bᴹ} e Ψ γ x u uᴹ =
  carry {A = Σω _ (Tyᴹ Γᴹ i)} {x = A , Aᴹ} (λ X e → of (snd X) Ψ γ x (u [ id ] cong (_[ γ ]T) (sym (fstω e)))) uᴹ {B , Bᴹ} (symω e)

cast-shift : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} (e : Bᴹ is Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) u (uᴹ : of Aᴹ Ψ γ x u)
  Φ (ρ : Φ ⇒ Ψ) → of-shift Bᴹ Ψ γ x (u [ id ] cong (_[ γ ]T) (fstω e)) (cast {Aᴹ = Aᴹ} {Bᴹ} e Ψ γ x u uᴹ) Φ ρ
    ≡ cast {Aᴹ = Aᴹ} {Bᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (u [ ρ ] refl) (of-shift Aᴹ Ψ γ x u uᴹ Φ ρ)
cast-shift refl Ψ γ x u uᴹ Φ ρ = refl

-- Moving a value only depends on what the two types say about the term. If they say the same, the value stays.
says : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} (e : Bᴹ is Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) u →
  of Aᴹ Ψ γ x u ≡ of Bᴹ Ψ γ x (u [ id ] cong (_[ γ ]T) (fstω e))
says refl Ψ γ x u = refl

cast-says : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} (e : Bᴹ is Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) u (uᴹ : of Aᴹ Ψ γ x u) →
  cast {Aᴹ = Aᴹ} {Bᴹ} e Ψ γ x u uᴹ ≡ carry₀ (λ S _ → S) uᴹ (says {Aᴹ = Aᴹ} {Bᴹ} e Ψ γ x u)
cast-says refl Ψ γ x u uᴹ = refl

-- The same term at an equal type
retype : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {t : Tm Γ A} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} (e : Bᴹ is Aᴹ) → Tmᴹ Γᴹ Aᴹ t → Tmᴹ Γᴹ Bᴹ (t [ id ] fstω e)
retype {t = t} {Aᴹ} {Bᴹ} e tᴹ = tm (λ Ψ γ x → cast {Aᴹ = Aᴹ} {Bᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x))
  (λ Ψ γ x Φ ρ → trans (cast-shift {Aᴹ = Aᴹ} {Bᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x) Φ ρ)
    (cong (cast {Aᴹ = Aᴹ} {Bᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (t [ γ ∘ ρ ] refl)) (value-shift tᴹ Ψ γ x Φ ρ)))

_[_]ᶜ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → Tyᴹ Δᴹ i (A [ σ ]T)
of (_[_]ᶜ Aᴹ {σ} σᴹ) Ψ γ x = of Aᴹ Ψ (σ ∘ γ) (go σᴹ x)
of-shift (_[_]ᶜ Aᴹ {σ} σᴹ) Ψ γ x = of-shift Aᴹ Ψ (σ ∘ γ) (go σᴹ x)
of-id (_[_]ᶜ Aᴹ {σ} σᴹ) Ψ γ x = of-id Aᴹ Ψ (σ ∘ γ) (go σᴹ x)
of-∘ (_[_]ᶜ Aᴹ {σ} σᴹ) Ψ γ x = of-∘ Aᴹ Ψ (σ ∘ γ) (go σᴹ x)

pulled : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} {t : Tm Γ A} {Aᴹ : Tyᴹ Γᴹ i A} → Tmᴹ Γᴹ Aᴹ t → {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) →
  Tmᴹ Δᴹ (Aᴹ [ σᴹ ]ᶜ) (t [ σ ] refl)
value (pulled tᴹ {σ} σᴹ) Ψ γ x = value tᴹ Ψ (σ ∘ γ) (go σᴹ x)
value-shift (pulled tᴹ {σ} σᴹ) Ψ γ x = value-shift tᴹ Ψ (σ ∘ γ) (go σᴹ x)

substitutions : Substitutions
substitutions = record
  { idᴹ = sub (λ Ψ γ x → at x Ψ id) (λ Ψ γ x → at-move x Ψ id)
  ; _∘ᴹ_ = λ {δ = δ} σᴹ δᴹ → sub (λ Ψ γ x → to σᴹ Ψ (δ ∘ γ) (go δᴹ x)) (λ Ψ γ x → to-move σᴹ Ψ (δ ∘ γ) (go δᴹ x))
  ; _[_]Tᴹ = λ Aᴹ σᴹ → Aᴹ [ σᴹ ]ᶜ
  ; _[_]ᴹ_ = λ tᴹ σᴹ e → retype e (pulled tᴹ σᴹ)
  ; _[_]Iᴹ = λ _ _ → int
  ; assᴹ = refl
  ; idlᴹ = refl
  ; idrᴹ = refl
  ; [id]Tᴹ = refl
  ; [∘]Tᴹ = refl
  ; [id]Iᴹ = refl
  ; [∘]Iᴹ = refl
  ; [id]tᴹ = λ e → refl
  ; [∘]tᴹ = λ { refl refl e'' → refl }
  }
