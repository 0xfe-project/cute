module Kernel.WholeMeanings where

open import Equality
open import Syntax.Contexts
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Universes
open import Terms.Larger using (larger)
open import Terms.TwoUniverses
open import Kernel.Heff hiding (Int; each)
open import Kernel.LevelCorrect using (level)
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)

-- The relation of Kernel/Meanings.agda, for the whole language: everything below is the same text as there and in Kernel/Worlds.agda, and
-- check-copies.py compares them. Here it is about the types and terms of Syntax/.

-- What a variable of the kernel stands for: an element of a type, a place, or nothing yet
data Entry (Γ : Con) : Set where
  nothing : Entry Γ
  place : Int Γ → Entry Γ
  element : {i : Nat} (A : Ty Γ i) → Tm Γ A → Entry Γ

moved : Sub Δ Γ → Entry Γ → Entry Δ
moved σ nothing = nothing
moved σ (place r) = place (r [ σ ]I)
moved σ (element A t) = element (A [ σ ]T) (t [ σ ] refl)

-- What a definition stands for at every choice of numbers for its level variables.
record Definitions : Set where
  field
    entry : String → (Nat → Nat) → Entry ◇
open Definitions public

-- What the level variables of a definition are when it is used at the levels ks
chosen : (Nat → Nat) → List K.Level → Nat → Nat
chosen at ks v = level at (fromMaybe (K.level-variable v) (list-index v ks))

-- The entries that the variables of a term stand for, with the newest one first
Entries : Con → Set
Entries Γ = List (Entry Γ)

seen : Sub Δ Γ → Entries Γ → Entries Δ
seen σ = list-map (moved σ)

with-element : (A : Ty Γ i) → Entries Γ → Entries (Γ ▷ A)
with-element A S = element (A [ p ]T) (q refl) ∷ seen p S

with-place : Entries Γ → Entries (Γ ▷I)
with-place S = place qI ∷ seen pI S

data At {Γ : Con} : Entries Γ → Nat → Entry Γ → Set where
  here : ∀ {S x} → At (x ∷ S) zero x
  there : ∀ {S n x y} → At S n x → At (y ∷ S) (suc n) x

data Nowhere : Set where

data Is-element {Γ : Con} : Entry Γ → Prop where
  is-element : {A : Ty Γ i} {t : Tm Γ A} → Is-element (element A t)

type : Ty Γ i → Entry Γ
type {i = i} A = element (U i) (code A refl)

-- A level, or each level of a list, uses only the first level variables.
Below : Nat → K.Level → Prop
Below count l = list-all (λ v → v < count) (K.variablesIn l) ≡ True

data All-below (count : Nat) : List K.Level → Prop where
  [] : All-below count []
  _∷_ : ∀ {l ls} → Below count l → All-below count ls → All-below count (l ∷ ls)

module _ (means : Definitions) where
  -- A name that means an element of a type at every choice of its level variables, and depends on no others
  record Known (n : String) (count : Nat) : Prop where
    field
      an-element : ∀ at → Is-element (means .entry n at)
      fixed : ∀ {at at' : Nat → Nat} → (∀ v → (v < count) ≡ True → at v ≡ at' v) → means .entry n at ≡ means .entry n at'
  open Known public

  -- Which term of the language a term of the kernel stands for. There is a rule for each part of the kernel's language that is
  -- covered. A term with any other part stands for nothing. Its level variables are below count.
  data Term-is (count : Nat) (at : Nat → Nat) {Γ : Con} (S : Entries Γ) : Term → Entry Γ → Set where
    var-is : ∀ {n x} → At S n x → Term-is count at S (Var n) x
    const-is : ∀ {n ks x} → Known n (list-length ks) → All-below count ks → x ≡ moved ε (means .entry n (chosen at ks)) → Term-is count at S (Const n ks) x
    univ-is : ∀ {l x} → Below count l → x ≡ type (U (level at l)) → Term-is count at S (Univ l) x
    pi-is : ∀ {n a b x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Term-is count at S a (type A) → Term-is count at (with-element A S) b (type B) →
      x ≡ type (Π A B s) → Term-is count at S (Pi n a b) x
    lam-is : ∀ {n b x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm (Γ ▷ A) B} → Term-is count at (with-element A S) b (element B t) →
      x ≡ element (Π A B s) (lam {B = B} {s} t refl) → Term-is count at S (Lam n b) x
    app-is : ∀ {o f u x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {a : Tm Γ A} → Term-is count at S f (element (Π A B s) t) →
      Term-is count at S u (element A a) → x ≡ element (B [ ⟨ a ⟩ ]T) (app {B = B} {s} t refl a refl) → Term-is count at S (App o f u) x
    sigma-is : ∀ {n a b x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Term-is count at S a (type A) → Term-is count at (with-element A S) b (type B) →
      x ≡ type (Σ A B s) → Term-is count at S (Sigma n a b) x
    tuple-is : ∀ {a b x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} → Term-is count at S a (element A t) →
      Term-is count at S b (element (B [ ⟨ t ⟩ ]T) u) → x ≡ element (Σ A B s) (pair {B = B} {s} t u refl) → Term-is count at S (Tuple a b) x
    fst-is : ∀ {u x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} → Term-is count at S u (element (Σ A B s) t) →
      x ≡ element A (part₁ {B = B} {s} t refl refl) → Term-is count at S (Fst u) x
    snd-is : ∀ {u x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} → Term-is count at S u (element (Σ A B s) t) →
      x ≡ element (B [ ⟨ part₁ {B = B} {s} t refl refl ⟩ ]T) (part₂ {B = B} {s} t refl refl) → Term-is count at S (Snd u) x
    path-is : ∀ {n a u v x i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} →
      Term-is count at (with-place S) a (type A) → Term-is count at S u (element (A [ ⟨ start ⟩I ]T) s) →
      Term-is count at S v (element (A [ ⟨ finish ⟩I ]T) e) → x ≡ type (Path A s e) → Term-is count at S (PathP n a u v) x
    along-is : ∀ {n b x i} {A : Ty (Γ ▷I) i} {t : Tm (Γ ▷I) A} → Term-is count at (with-place S) b (element A t) →
      x ≡ element (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) → Term-is count at S (PLam n b) x
    point-is : ∀ {t u v r x i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)}
      {w : Tm Γ (Path A s e)} {k : Int Γ} →
      Term-is count at S t (element (Path A s e) w) → Term-is count at S u (element (A [ ⟨ start ⟩I ]T) s) →
      Term-is count at S v (element (A [ ⟨ finish ⟩I ]T) e) → Term-is count at S r (place k) →
      x ≡ element (A [ ⟨ k ⟩I ]T) (point w refl k refl) → Term-is count at S (PApp t u v r) x
    start-is : ∀ {x} → x ≡ place start → Term-is count at S DimZero x
    finish-is : ∀ {x} → x ≡ place finish → Term-is count at S DimOne x
    meet-is : ∀ {r s x} {k l : Int Γ} → Term-is count at S r (place k) → Term-is count at S s (place l) → x ≡ place (k ∩ l) →
      Term-is count at S (DimMeet r s) x
    join-is : ∀ {r s x} {k l : Int Γ} → Term-is count at S r (place k) → Term-is count at S s (place l) → x ≡ place (k ∪ l) →
      Term-is count at S (DimJoin r s) x
    opposite-is : ∀ {r x} {k : Int Γ} → Term-is count at S r (place k) → x ≡ place (opposite k) → Term-is count at S (DimNegate r) x
    let-is : ∀ {n a u b x i} {A : Ty Γ i} {t : Tm Γ A} → Term-is count at S a (type A) → Term-is count at S u (element A t) →
      Term-is count at (element A t ∷ S) b x → Term-is count at S (Let n a u b) x

-- The term a stands for a type, and the term b stands for an element of it.
data Typed (means : Definitions) (count : Nat) (a b : Term) (at : Nat → Nat) : Set where
  typed : ∀ {i} {A : Ty ◇ i} {t : Tm ◇ A} → Term-is means count at [] a (type A) → Term-is means count at [] b (element A t) → Typed means count a b at
