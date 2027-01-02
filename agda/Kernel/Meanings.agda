module Kernel.Meanings where

open import Equality
open import Syntax.Contexts
open import Terms.TwoUniverses using (Π; lam; app; Πη; Σ; pair; part₁; part₂; pair-parts)
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Kan using (Unchanging; transp)
open import Syntax.Universes
open import Terms.Larger using (larger)
open import Kernel.Heff hiding (Int; each)
open import Kernel.LevelCorrect using (level)
open import Kernel.Worlds
open import Kernel.Covered using (Uses; With-paths; With-transport)
import Kernel.Interval as K
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Value

-- What a definition stands for at every choice of numbers for its level variables.
record Definitions : Set where
  field
    uses : Uses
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

-- What is under a binder: a type, and an entry that can use an element of it
data Body (Γ : Con) : Set where
  body : {i : Nat} (A : Ty Γ i) → Entry (Γ ▷ A) → Body Γ

moved-body : Sub Δ Γ → Body Γ → Body Δ
moved-body σ (body A x) = body (A [ σ ]T) (moved (σ ↑) x)

-- What is under the binder of a function that was carried along a line
opaque
  carried-body : ∀ {i j k} (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : k ≡ larger i j) (m : Int Γ) → Unchanging (Π A B s) m → Tm Γ (Π A B s [ ⟨ start ⟩I ]T) → Body Γ
  carried-body A B s m c t = body (A [ ⟨ finish ⟩I ]T) (element (B [ ⟨ finish ⟩I ↑ ]T)
    (app {A = A [ ⟨ finish ⟩I ∘ p ]T} {B [ (⟨ finish ⟩I ∘ p) ↑ ]T} {s} (transp (Π A B s) m c t refl [ p ] refl) refl (q refl) refl))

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
      With-paths (means .uses) → Term-is count at (with-place S) a (type A) → Term-is count at S u (element (A [ ⟨ start ⟩I ]T) s) →
      Term-is count at S v (element (A [ ⟨ finish ⟩I ]T) e) → x ≡ type (Path A s e) → Term-is count at S (PathP n a u v) x
    along-is : ∀ {n b x i} {A : Ty (Γ ▷I) i} {t : Tm (Γ ▷I) A} → Term-is count at (with-place S) b (element A t) →
      x ≡ element (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) → Term-is count at S (PLam n b) x
    point-is : ∀ {t u v r x i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)}
      {w : Tm Γ (Path A s e)} {k : Int Γ} →
      Term-is count at S t (element (Path A s e) w) → Term-is count at S u (element (A [ ⟨ start ⟩I ]T) s) →
      Term-is count at S v (element (A [ ⟨ finish ⟩I ]T) e) → Term-is count at S r (place k) →
      x ≡ element (A [ ⟨ k ⟩I ]T) (point w refl k refl) → Term-is count at S (PApp t u v r) x
    transp-is : ∀ {n a r u x i} {A : Ty (Γ ▷I) i} {k : Int Γ} {c : Unchanging A k} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} → With-transport (means .uses) →
      Term-is count at (with-place S) a (type A) → Term-is count at S r (place k) → Term-is count at S u (element (A [ ⟨ start ⟩I ]T) t) →
      x ≡ element (A [ ⟨ finish ⟩I ]T) (transp A k c t refl) → Term-is count at S (Transp n a r u) x
    start-is : ∀ {x} → x ≡ place start → Term-is count at S DimZero x
    finish-is : ∀ {x} → x ≡ place finish → Term-is count at S DimOne x
    meet-is : ∀ {r s x} {k l : Int Γ} → Term-is count at S r (place k) → Term-is count at S s (place l) → x ≡ place (k ∩ l) →
      Term-is count at S (DimMeet r s) x
    join-is : ∀ {r s x} {k l : Int Γ} → Term-is count at S r (place k) → Term-is count at S s (place l) → x ≡ place (k ∪ l) →
      Term-is count at S (DimJoin r s) x
    opposite-is : ∀ {r x} {k : Int Γ} → Term-is count at S r (place k) → x ≡ place (opposite k) → Term-is count at S (DimNegate r) x
    let-is : ∀ {n a u b x i} {A : Ty Γ i} {t : Tm Γ A} → Term-is count at S a (type A) → Term-is count at S u (element A t) →
      Term-is count at (element A t ∷ S) b x → Term-is count at S (Let n a u b) x

  -- Only what is built from a variable can unfold, and not the variable itself.
  Can-unfold : Neutral → Unfolding → Set
  Can-unfold (NVar n) (Unfolds h r) = Nowhere
  Can-unfold n u = Unit

  module _ (at : Nat → Nat) where
    -- Which entry a value stands for in a world. The level variables that are not replaced are the numbers in at.
    data Value-is {Γ : Con} (ρ : World Γ) : Value → Entry Γ → Set
    data Later-is {Γ : Con} (ρ : World Γ) : Run Value → Entry Γ → Set
    data Neutral-is {Γ : Con} (ρ : World Γ) : Neutral → Entry Γ → Set
    data Unfolding-is {Γ : Con} (ρ : World Γ) : Unfolding → Entry Γ → Set
    data Closure-is {Γ : Con} (ρ : World Γ) : Clo → Body Γ → Set
    data Line-is {Γ : Con} (ρ : World Γ) : Line → Entry (Γ ▷I) → Set
    data Values-are {Γ : Con} (ρ : World Γ) : List Value → Entries Γ → Set

    data Value-is {Γ} ρ where
      univ-is : ∀ {l x} → x ≡ type (U (level at l)) → Value-is ρ (VUniv l) x
      pi-is : ∀ {n a b x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Value-is ρ a (type A) → Closure-is ρ b (body A (type B)) →
        x ≡ type (Π A B s) → Value-is ρ (VPi n a b) x
      lam-is : ∀ {n b x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm (Γ ▷ A) B} → Closure-is ρ b (body A (element B t)) →
        x ≡ element (Π A B s) (lam {B = B} {s} t refl) → Value-is ρ (VLam n b) x
      sigma-is : ∀ {n a b x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Value-is ρ a (type A) → Closure-is ρ b (body A (type B)) →
        x ≡ type (Σ A B s) → Value-is ρ (VSigma n a b) x
      tuple-is : ∀ {a b x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} → Value-is ρ a (element A t) →
        Value-is ρ b (element (B [ ⟨ t ⟩ ]T) u) → x ≡ element (Σ A B s) (pair {B = B} {s} t u refl) → Value-is ρ (VTuple a b) x
      path-is : ∀ {n a u v x i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} →
        With-paths (means .uses) → Line-is ρ a (type A) → Value-is ρ u (element (A [ ⟨ start ⟩I ]T) s) → Value-is ρ v (element (A [ ⟨ finish ⟩I ]T) e) →
        x ≡ type (Path A s e) → Value-is ρ (VPathP n a u v) x
      along-is : ∀ {n b x i} {A : Ty (Γ ▷I) i} {t : Tm (Γ ▷I) A} → Line-is ρ b (element A t) →
        x ≡ element (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) → Value-is ρ (VPLam n b) x
      dim-is : ∀ {r x} {k : Int Γ} → Point-is ρ r k → x ≡ place k → Value-is ρ (VDim r) x
      neutral-is : ∀ {n u x} → Neutral-is ρ n x → Unfolding-is ρ u x → Can-unfold n u → Value-is ρ (VNeutral n u) x
      lazy-is : ∀ {r x} → Later-is ρ r x → Value-is ρ (VLazy r) x

    data Later-is ρ where
      done-is : ∀ {v x} → Value-is ρ v x → Later-is ρ (done v) x
      refused-is : ∀ {x} → Later-is ρ refused x
      stuck-is : ∀ {x} → Later-is ρ stuck x

    data Neutral-is {Γ} ρ where
      var-is : ∀ {n x i} {A : Ty Γ i} {t : Tm Γ A} → ρ n ≡ element A t → x ≡ element A t → Neutral-is ρ (NVar n) x
      const-is : ∀ {n ks x} → Known n (list-length ks) → x ≡ moved ε (means .entry n (chosen at ks)) → Neutral-is ρ (NConst n ks) x
      app-is : ∀ {n o u x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {a : Tm Γ A} → Neutral-is ρ n (element (Π A B s) t) →
        Value-is ρ u (element A a) → x ≡ element (B [ ⟨ a ⟩ ]T) (app {B = B} {s} t refl a refl) → Neutral-is ρ (NApp n o u) x
      fst-is : ∀ {n x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} → Neutral-is ρ n (element (Σ A B s) t) →
        x ≡ element A (part₁ {B = B} {s} t refl refl) → Neutral-is ρ (NFst n) x
      snd-is : ∀ {n x i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} → Neutral-is ρ n (element (Σ A B s) t) →
        x ≡ element (B [ ⟨ part₁ {B = B} {s} t refl refl ⟩ ]T) (part₂ {B = B} {s} t refl refl) → Neutral-is ρ (NSnd n) x
      point-is : ∀ {n u v r x i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)}
        {w : Tm Γ (Path A s e)} {k : Int Γ} →
        Neutral-is ρ n (element (Path A s e) w) → Value-is ρ u (element (A [ ⟨ start ⟩I ]T) s) →
        Value-is ρ v (element (A [ ⟨ finish ⟩I ]T) e) → Point-is ρ r k →
        x ≡ element (A [ ⟨ k ⟩I ]T) (point w refl k refl) → Neutral-is ρ (NPApp n u v r) x

      transp-is : ∀ {n a r u x i} {A : Ty (Γ ▷I) i} {k : Int Γ} {c : Unchanging A k} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} → With-transport (means .uses) →
        Line-is ρ a (type A) → Point-is ρ r k → Value-is ρ u (element (A [ ⟨ start ⟩I ]T) t) →
        x ≡ element (A [ ⟨ finish ⟩I ]T) (transp A k c t refl) → Neutral-is ρ (NTransp n a r u) x

    data Unfolding-is ρ where
      rigid-is : ∀ {x} → Unfolding-is ρ Rigid x
      unfolds-is : ∀ {h r x} → Later-is ρ r x → Unfolding-is ρ (Unfolds h r) x

    -- The values of an environment stand for what the variables of its term stand for, seen from here.
    data Closure-is {Γ} ρ where
      closure-is : ∀ {env b w count at'} {Θ : Con} {S : Entries Θ} {σ : Sub Γ Θ} {i} {A : Ty Θ i} {x : Entry (Θ ▷ A)} →
        Values-are ρ (Environment.values env) (seen σ S) → chosen at (Environment.levels env) ≡ at' →
        Term-is count at' (with-element A S) b x → w ≡ moved-body σ (body A x) → Closure-is ρ (closure env b) w
      afterward-is : ∀ {s b w} {Θ : Con} {ρ' : World Θ} {σ : Sub Γ Θ} {w' : Body Θ} → Closure-is ρ' b w' → Through ρ' s ρ σ →
        w ≡ moved-body σ w' → Closure-is ρ (afterward s b) w
      applied-is : ∀ {n v w i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} → Value-is ρ v (element (Π A B s) t) →
        w ≡ body A (element B (app {B = B [ p ↑ ]T} {s} (t [ p ] refl) refl (q refl) refl)) → Closure-is ρ (convertRigid-clo n v) w
      applied-too-is : ∀ {n v w i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} → Value-is ρ v (element (Π A B s) t) →
        w ≡ body A (element B (app {B = B [ p ↑ ]T} {s} (t [ p ] refl) refl (q refl) refl)) → Closure-is ρ (convertRigid-clo2 v n) w

      -- A function that was carried along a line whose variable is l
      carried-is : ∀ {o l a b r v w i j k} {Θ : Con} {ρ' : World Θ} {σ : Sub Γ Θ} {A : Ty (Θ ▷I) i} {B : Ty (Θ ▷I ▷ A) j} {s : k ≡ larger i j} {m : Int Θ} {c : Unchanging (Π A B s) m}
        {t : Tm Θ (Π A B s [ ⟨ start ⟩I ]T)} → With-transport (means .uses) →
        Value-is (ρ' ▷I[ l ]) a (type A) → Closure-is (ρ' ▷I[ l ]) b (body A (type B)) → Point-is ρ' r m → Value-is ρ' v (element (Π A B s [ ⟨ start ⟩I ]T) t) → Through ρ' [] ρ σ →
        w ≡ moved-body σ (carried-body A B s m c t) →
        Closure-is ρ (transportFunction o l a b r v) w

    data Line-is {Γ} ρ where
      line-is : ∀ {env b x count at'} {Θ : Con} {S : Entries Θ} {σ : Sub Γ Θ} {y : Entry (Θ ▷I)} →
        Values-are ρ (Environment.values env) (seen σ S) → chosen at (Environment.levels env) ≡ at' →
        Term-is count at' (with-place S) b y → x ≡ moved (σ ↑I) y → Line-is ρ (line env b) x
      afterward-is : ∀ {s b x} {Θ : Con} {ρ' : World Θ} {σ : Sub Γ Θ} {y : Entry (Θ ▷I)} → Line-is ρ' b y → Through ρ' s ρ σ →
        x ≡ moved (σ ↑I) y → Line-is ρ (afterward s b) x
      abstracted-is : ∀ {l v x} {Θ : Con} {ρ' : World Θ} {σ : Sub Γ Θ} {y : Entry (Θ ▷I)} → Value-is (ρ' ▷I[ l ]) v y →
        Through ρ' [] ρ σ → x ≡ moved (σ ↑I) y → Line-is ρ (abstracted l v) x

    data Values-are ρ where
      [] : Values-are ρ [] []
      _∷_ : ∀ {v vs x S} → Value-is ρ v x → Values-are ρ vs S → Values-are ρ (v ∷ vs) (x ∷ S)
