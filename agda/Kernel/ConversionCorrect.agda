module Kernel.ConversionCorrect where

open import Equality
open import Syntax.Contexts
open import Terms.TwoUniverses using (Π; lam; app; Πη; Σ; pair; part₁; part₂; pair-parts)
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Kan using (Unchanging)
open import Syntax.Universes
open import Kernel.Heff hiding (Int; each)
open import Kernel.IntervalCorrect hiding (within; +-next; compared)
open import Kernel.LevelCorrect using (level; +-next; +-zero)
open import Terms.Larger using (larger)
open import Kernel.Worlds
open import Kernel.SolvedFaces using (outlined-element; outlined-place)
open import Kernel.Meanings
open import Kernel.Moves
open import Kernel.Parts
open import Kernel.Carried using (carried-to)
open import Kernel.EvalCorrect hiding (inside; insideI; free)
import Kernel.EvalCorrect as Evaluator
import Kernel.Interval as K
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Value
open import Kernel.Eval hiding (second)
import Kernel.Eval as E
open import Kernel.Conversion

-- What the kernel compares: two elements of one type, or two types, which may be in different universes
data Alike {Γ : Con} : Entry Γ → Entry Γ → Set where
  alike : {A : Ty Γ i} {t u : Tm Γ A} → Alike (element A t) (element A u)
  types : ∀ {x y} (A : Ty Γ i) (B : Ty Γ j) → x ≡ type A → y ≡ type B → Alike x y

-- If the answer is True, the two entries are the same.
Same-if : Entry Γ → Entry Γ → Bool → Set
Same-if x y b = b ≡ True → Sure (x ≡ y)

True-only : {P : Set} → False ≡ True → P
True-only ()

different : {x y : Entry Γ} → Holds (Same-if x y) (done False)
different = yields True-only

-- What follows from a property of the result
implied : {A : Set} {P Q : A → Set} {m : Run A} → (∀ {x} → P x → Q x) → Holds P m → Holds Q m
implied k (yields h) = yields (k h)
implied k refuses = refuses
implied k stops = stops

same-as : {x x' y y' : Entry Γ} {m : Run Bool} → x ≡ x' → y ≡ y' → Holds (Same-if x y) m → Holds (Same-if x' y') m
same-as e e' = implied λ h t → sure (trans (sym e) (trans (Sure.known (h t)) e'))

both : {x y : Entry Γ} {x' y' : Entry Δ} {m n : Run Bool} → Holds (Same-if x y) m → (x ≡ y → Holds (Same-if x' y') n) →
  Holds (Same-if x' y') (m >>= λ b → if b then n else done False)
both {n = n} h k = and-then h λ {b} s → by b s
  where
  by : ∀ b → Same-if _ _ b → Holds (Same-if _ _) (if b then n else done False)
  by True s = k (Sure.known (s refl))
  by False s = different

either : {x y : Entry Γ} {m n : Run Bool} → Holds (Same-if x y) m → Holds (Same-if x y) n → Holds (Same-if x y) (m >>= λ b → if b then done True else n)
either h k = and-then h λ where
  {True} s → yields s
  {False} s → k

when : {x y : Entry Γ} {n : Run Bool} (b : Bool) → (b ≡ True → Holds (Same-if x y) n) → Holds (Same-if x y) (if b then n else done False)
when b h = if-holds b h λ _ → different

-- What follows from the equality of two entries
follows : {x y : Entry Γ} {x' y' : Entry Δ} {m : Run Bool} → (x ≡ y → x' ≡ y') → Holds (Same-if x y) m → Holds (Same-if x' y') m
follows k = implied λ h t → sure (k (Sure.known (h t)))

-- A type of any size
data Some-type (Γ : Con) : Set where
  some-type : Ty Γ i → Some-type Γ

same-types : {A : Ty Γ i} {B : Ty Γ j} {t : Tm Γ A} {u : Tm Γ B} → element A t ≡ element B u → some-type A ≡ some-type B
same-types {Γ = Γ} {A = A} {B} {t} {u} e = by (moving e has-type)
  where
  moving : ∀ {x y} → x ≡ y → Has-type x _ A → Has-type y _ A
  moving refl a = a
  by : Has-type (element B u) _ A → some-type A ≡ some-type B
  by has-type = refl

-- The type of the argument
domain : Function Γ → Some-type Γ
domain (function A B s t) = some-type A

alike-at : {A : Ty Γ i} {A' : Ty Γ j} {t : Tm Γ A} {u : Tm Γ A'} → some-type A ≡ some-type A' → Alike (element A t) (element A' u)
alike-at {Γ = Γ} {A = A} {t = t} {u} e = taken To e (λ u → alike) u
  where
  To : Some-type Γ → Set
  To (some-type A') = (u : Tm Γ A') → Alike (element A t) (element A' u)

data Has {Γ : Con} (A : Ty Γ i) : Entry Γ → Set where
  has : (u : Tm Γ A) → Has A (element A u)

-- A type that no universe is
Apart : Ty Γ i → Prop
Apart {Γ} A = ∀ {t j} (X : Ty Γ j) → element A t ≡ type X → Never

impossible : {P : Set} → Never → P
impossible ()

has-left : {x y : Entry Γ} {A : Ty Γ i} {t : Tm Γ A} → Apart A → x ≡ element A t → Alike x y → Has A y
has-left {y = y} apart e h = by apart (taken (λ x → Alike x y) e h) refl
  where
  by : ∀ {i x} {A : Ty _ i} {t : Tm _ A} → Apart A → Alike x y → x ≡ element A t → Has A y
  by {A = A} apart (alike {u = u}) e = taken To (sym (same-types e)) has u
    where
    To : Some-type _ → Set
    To (some-type B) = (u : Tm _ B) → Has A (element B u)
  by apart (types X Y d _) e = impossible (apart X (trans (sym e) d))

has-right : {x y : Entry Γ} {A : Ty Γ i} {t : Tm Γ A} → Apart A → y ≡ element A t → Alike x y → Has A x
has-right apart e h = has-left apart e (flipped h)
  where
  flipped : ∀ {x y} → Alike x y → Alike y x
  flipped alike = alike
  flipped (types A B d e) = types B A e d

-- Types that are the same as elements of a universe are the same types.
type-known : {A B : Ty Γ i} → type A ≡ type B → A ≡ B
type-known e = cong El (same-term e)

types-known : {A : Ty Γ i} {B : Ty Γ j} → type A ≡ type B → some-type A ≡ some-type B
types-known {A = A} {B} e = by A B (number (same-size e)) e
  where
  number : {m n : Nat} → suc m ≡ suc n → m ≡ n
  number refl = refl
  by : (A : Ty Γ i) (B : Ty Γ j) → i ≡ j → type A ≡ type B → some-type A ≡ some-type B
  by A B refl e = cong some-type (type-known {A = A} {B} e)

-- Levels
sameLevel-right : ∀ at ctx l k → Holds (λ b → b ≡ True → Sure (level at l ≡ level at k)) (sameLevel ctx l k)
sameLevel-right at ctx l k = if-holds (l == k) (λ e → yields λ _ → sure (Kernel.LevelCorrect.same-right at l k e)) λ _ →
  and-then (kept l) λ {l'} e → and-then (kept k) λ {k'} d → yields λ t →
    sure (trans (cong (level at) (sym (Sure.known e))) (trans (Kernel.LevelCorrect.same-right at l' k' t) (cong (level at) (Sure.known d))))
  where
  kept : ∀ l → Holds (λ l' → Sure (l' ≡ l)) (settledLevel ctx l)
  kept l = if-holds (list-all (λ v → (v >= 0)) (K.variablesIn l)) (λ _ → yields (sure refl)) λ _ → stops

chosen-same : ∀ at ctx ks ls → Holds (λ b → b ≡ True → Sure (chosen at ks ≡ chosen at ls)) (sameLevels ctx ks ls)
chosen-same at ctx ks ls = if-holds (list-length ks == list-length ls) (λ e → implied (λ h t → sure (pointwise λ v → Sure.known (h t) v)) (all ks ls (same (list-length ks) (list-length ls) e))) λ _ → yields True-only
  where
  Equal-at : List K.Level → List K.Level → Prop
  Equal-at ks ls = ∀ v {d} → level at (fromMaybe d (list-index v ks)) ≡ level at (fromMaybe d (list-index v ls))
  next : ∀ {k l ks ls} → level at k ≡ level at l → Equal-at ks ls → Equal-at (k ∷ ks) (l ∷ ls)
  next e h zero = e
  next e h (suc v) = h v
  one-less : {m n : Nat} → suc m ≡ suc n → m ≡ n
  one-less refl = refl
  all : ∀ ks ls → list-length ks ≡ list-length ls → Holds (λ b → b ≡ True → Sure (Equal-at ks ls)) (list-all! (λ (l , k) → sameLevel ctx l k) (list-zip ks ls))
  all [] [] e = yields λ _ → sure λ v → refl
  all (k ∷ ks) (l ∷ ls) e = and-then (sameLevel-right at ctx k l) λ where
    {True} h → implied (λ r t → sure (next (Sure.known (h refl)) (Sure.known (r t)))) (all ks ls (one-less e))
    {False} h → yields True-only

private variable
  k i' j' k' : Nat

module _ (means : Definitions) (at : Nat → Nat) where

  private
    Gives' : World Γ → Entry Γ → Value → Set
    Gives' = Gives means at

    Fits' : Context → World Γ → Set
    Fits' = Fits-in means at

    Named : World Γ → Entry Γ → Neutral → Set
    Named ρ x n = Neutral-is means at ρ n x

  module Same {Γ : Con} (f : Faceless Γ) where
    functions-are-apart : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Apart (Π A B s)
    functions-are-apart {s = s} X e = by s X (same-size e) e
      where
      by : ∀ {i j k l} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} (s : k ≡ larger i j) {t} (X : Ty Γ l) → k ≡ suc l → element (Π A B s) t ≡ type X → Never
      by s X refl e = functions-apart f {s = s} (sym (same-type e))

    pairs-are-apart : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Apart (Σ A B s)
    pairs-are-apart {s = s} X e = by s X (same-size e) e
      where
      by : ∀ {i j k l} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} (s : k ≡ larger i j) {t} (X : Ty Γ l) → k ≡ suc l → element (Σ A B s) t ≡ type X → Never
      by s X refl e = pairs-apart f {s = s} (sym (same-type e))

    paths-are-apart : {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → Apart (Path A s e)
    paths-are-apart X e = by X (same-size e) e
      where
      by : ∀ {j} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {t} (X : Ty Γ j) → i ≡ suc j → element (Path A s e) t ≡ type X → Never
      by X refl e = paths-apart f (sym (same-type e))

    -- Equal functions, pairs and paths give equal results, and have equal parts.
    domain-same : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Π A' B' s')} →
      element (Π A B s) t ≡ element (Π A' B' s') t' → some-type A ≡ some-type A'
    domain-same e = cong domain (functions-same f e)

    app-same : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {a : Tm Γ A} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Π A' B' s')} {a' : Tm Γ A'} →
      element (Π A B s) t ≡ element (Π A' B' s') t' → element A a ≡ element A' a' →
      element (B [ ⟨ a ⟩ ]T) (app {B = B} {s} t refl a refl) ≡ element (B' [ ⟨ a' ⟩ ]T) (app {B = B'} {s'} t' refl a' refl)
    app-same e h = by (functions-same f e) h
      where
      by : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {a : Tm Γ A} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Π A' B' s')} {a' : Tm Γ A'} →
        function A B s t ≡ function A' B' s' t' → element A a ≡ element A' a' →
        element (B [ ⟨ a ⟩ ]T) (app {B = B} {s} t refl a refl) ≡ element (B' [ ⟨ a' ⟩ ]T) (app {B = B'} {s'} t' refl a' refl)
      by refl h with same-term h
      ... | refl = refl

    first-same : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Σ A' B' s')} →
      element (Σ A B s) t ≡ element (Σ A' B' s') t' → element A (part₁ {B = B} {s} t refl refl) ≡ element A' (part₁ {B = B'} {s'} t' refl refl)
    first-same e = cong first-entry (pairs-same f e)

    second-same : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {A' : Ty Γ i'} {B' : Ty (Γ ▷ A') j'} {s' : k' ≡ larger i' j'} {t' : Tm Γ (Σ A' B' s')} →
      element (Σ A B s) t ≡ element (Σ A' B' s') t' → element (B [ ⟨ part₁ {B = B} {s} t refl refl ⟩ ]T) (part₂ {B = B} {s} t refl refl) ≡
        element (B' [ ⟨ part₁ {B = B'} {s'} t' refl refl ⟩ ]T) (part₂ {B = B'} {s'} t' refl refl)
    second-same e = cong second-entry (pairs-same f e)

    point-same : {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
      {A' : Ty (Γ ▷I) j} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} {w' : Tm Γ (Path A' s' e')} {k l : Int Γ} → k ≡ l →
      element (Path A s e) w ≡ element (Path A' s' e') w' → element (A [ ⟨ k ⟩I ]T) (point w refl k refl) ≡ element (A' [ ⟨ l ⟩I ]T) (point w' refl l refl)
    point-same {k = k} refl h = sized (same-size h) h
      where
      typed : {i : Nat} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
        {A' : Ty (Γ ▷I) i} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} {w' : Tm Γ (Path A' s' e')} → between-ends A s e ≡ between-ends A' s' e' →
        element (Path A s e) w ≡ element (Path A' s' e') w' → element (A [ ⟨ k ⟩I ]T) (point w refl k refl) ≡ element (A' [ ⟨ k ⟩I ]T) (point w' refl k refl)
      typed refl h with same-term h
      ... | refl = refl
      sized : {i j : Nat} → i ≡ j → {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)}
        {A' : Ty (Γ ▷I) j} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} {w' : Tm Γ (Path A' s' e')} →
        element (Path A s e) w ≡ element (Path A' s' e') w' → element (A [ ⟨ k ⟩I ]T) (point w refl k refl) ≡ element (A' [ ⟨ k ⟩I ]T) (point w' refl k refl)
      sized refl h = typed (of-paths f (same-type h)) h

  -- A function is its result at the new variable, a path is its point at the new place, and a pair is its two parts.
  lam-same : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm (Γ ▷ A) B} {f : Tm Γ (Π A B s)} →
    element B t ≡ element B (app {B = B [ p ↑ ]T} {s} (f [ p ] refl) refl (q refl) refl) → element (Π A B s) (lam {B = B} {s} t refl) ≡ element (Π A B s) f
  lam-same {A = A} {B} {s} e = trans (cong (λ t → element (Π A B s) (lam {B = B} {s} t refl)) (same-term e)) (cong (element (Π A B s)) (Πη {s = s}))

  along-same : {A : Ty (Γ ▷I) i} {t : Tm (Γ ▷I) A} {s : Tm Γ (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl))} →
    element A t ≡ Path-at s → element (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) ≡ element (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) s
  along-same {A = A} {t} {s} e = by (same-term e) refl refl
    where
    Whole = Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)
    by : ∀ {t'} → t' ≡ point (s [ pI ] refl) refl qI refl → (a : t' [ ⟨ start ⟩I ] refl ≡ t [ ⟨ start ⟩I ] refl) (b : t' [ ⟨ finish ⟩I ] refl ≡ t [ ⟨ finish ⟩I ] refl) →
      element Whole (along t' a b refl) ≡ element Whole s
    by refl a b = cong (element Whole) Pathη

  pair-same : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {w : Tm Γ (Σ A B s)} → t ≡ part₁ {B = B} {s} w refl refl →
    element (B [ ⟨ t ⟩ ]T) u ≡ element (B [ ⟨ part₁ {B = B} {s} w refl refl ⟩ ]T) (part₂ {B = B} {s} w refl refl) → element (Σ A B s) (pair {B = B} {s} t u refl) ≡ element (Σ A B s) w
  pair-same {A = A} {B} {s} refl e = trans (cong (λ u → element (Σ A B s) (pair {B = B} {s} _ u refl)) (same-term e)) (cong (element (Σ A B s)) (pair-parts {s = s}))

  -- The world under a binder
  inside : ∀ {ctx} {ρ : World Γ} (A : Ty Γ i) → Fits' ctx ρ → Fits' (extend ctx) (ρ ▷[ Context.level ctx ] A)
  inside = Evaluator.inside means at

  insideI : ∀ {ctx} {ρ : World Γ} → Fits' ctx ρ → Fits' (extend ctx) (ρ ▷I[ Context.level ctx ])
  insideI = Evaluator.insideI means at

  free : ∀ {ctx} {ρ : World Γ} → Fits' ctx ρ → ρ (Context.level ctx) ≡ nothing
  free = Evaluator.free means at

  fresh-right : ∀ {ctx} {ρ : World Γ} (A : Ty Γ i) → Gives' (ρ ▷[ Context.level ctx ] A) (element (A [ p ]T) (q refl)) (fresh ctx)
  fresh-right {ctx = ctx} {ρ} A = neutral-is (var-is (newest-element ρ (Context.level ctx) A) refl) rigid-is unit

  -- What is under a binder, seen with the new variable, is what it was.
  opened-right : ∀ f {ctx} {ρ : World Γ} {b} {A : Ty Γ i} {x} → Fits' ctx ρ → Closure-is means at ρ b (body A x) →
    Holds (Gives' (ρ ▷[ Context.level ctx ] A) x) (instantiate f b (extend ctx) (fresh ctx))
  opened-right f {ctx} {ρ} {A = A} {x} F b = holds-as means at (trans (moved-twice (p ↑) (id , q refl [ refl ]) x) (moved-id x))
    (instantiate-right means at f (closure-moves means at (past-element ρ (Context.level ctx) A (free F)) b) (inside A F) (q refl) (fresh-right {ctx = ctx} {ρ} A))

  opened-at : ∀ f {ctx} {ρ : World Γ} {b x} → Fits' ctx ρ → Line-is means at ρ b x →
    Holds (Gives' (ρ ▷I[ Context.level ctx ]) x) (E.at f b (extend ctx) (freshDim ctx))
  opened-at f {ctx} {ρ} {x = x} F b = holds-as means at (trans (moved-twice (pI ↑I) ⟨ qI ⟩I x) (moved-id x))
    (at-right means at f (line-moves means at (past-place ρ (Context.level ctx) (free F)) b) (insideI F) (new-point (Context.level ctx)))

  end-right : ∀ f {ctx} {ρ : World Γ} {b x r k} → Fits' ctx ρ → Line-is means at ρ b x → (∀ {Δ} {ρ : World Δ} → Point-is ρ r (k [ ε ]I)) →
    Holds (Gives' (ρ ▷I[ Context.level ctx ]) (moved pI (moved ⟨ k [ ε ]I ⟩I x))) (E.at f b (extend ctx) r)
  end-right f {ctx} {ρ} {x = x} {k = k} F b h = holds-as means at (trans (moved-twice (pI ↑I) ⟨ k [ ε ]I ⟩I x) (sym (moved-twice ⟨ k [ ε ]I ⟩I pI x)))
    (at-right means at f (line-moves means at (past-place ρ (Context.level ctx) (free F)) b) (insideI F) h)

  -- Values that were unfolded as far as needed
  folded-right : ∀ f {ctx} {ρ : World Γ} {x v} → Fits' ctx ρ → Gives' ρ x v → Holds (Gives' ρ x) (folded f ctx v)
  resettled-right : ∀ f {ctx} {ρ : World Γ} {x v} → Fits' ctx ρ → Gives' ρ x v → Holds (Gives' ρ x) (folded-resettled f ctx v)
  folded-right none F v = stops
  folded-right (more f) F (lazy-is r) = and-then (now means at r) (folded-right f F)
  folded-right (more f) {ctx} F v@(neutral-is {n} {x = x} n' u c) = either-way (stale ctx n)
    (and-then (holds-as means at (moved-id x) (rebuilt-right means at f F (through-same _) n')) (resettled-right f F)) (yields v)
  folded-right (more f) F v@(univ-is _) = whnf-right means at f F v
  folded-right (more f) F v@(pi-is _ _ _) = whnf-right means at f F v
  folded-right (more f) F v@(lam-is _ _) = whnf-right means at f F v
  folded-right (more f) F v@(sigma-is _ _ _) = whnf-right means at f F v
  folded-right (more f) F v@(tuple-is _ _ _) = whnf-right means at f F v
  folded-right (more f) F v@(path-is _ _ _ _ _) = whnf-right means at f F v
  folded-right (more f) F v@(along-is _ _) = whnf-right means at f F v
  folded-right (more f) F v@(dim-is _ _) = whnf-right means at f F v
  resettled-right none F v = stops
  resettled-right (more f) F v@(neutral-is _ _ _) = yields v
  resettled-right (more f) F v@(univ-is _) = folded-right f F v
  resettled-right (more f) F v@(pi-is _ _ _) = folded-right f F v
  resettled-right (more f) F v@(lam-is _ _) = folded-right f F v
  resettled-right (more f) F v@(sigma-is _ _ _) = folded-right f F v
  resettled-right (more f) F v@(tuple-is _ _ _) = folded-right f F v
  resettled-right (more f) F v@(path-is _ _ _ _ _) = folded-right f F v
  resettled-right (more f) F v@(along-is _ _) = folded-right f F v
  resettled-right (more f) F v@(dim-is _ _) = folded-right f F v
  resettled-right (more f) F v@(lazy-is _) = folded-right f F v

  -- The neutral values that a value unfolds to, one after the other, all stand for the same.
  data All-named (ρ : World Γ) (x : Entry Γ) : List Neutral → Set where
    [] : All-named ρ x []
    _∷_ : ∀ {n ns} → Named ρ x n → All-named ρ x ns → All-named ρ x (n ∷ ns)

  unfoldings-right : ∀ f {ctx} {ρ : World Γ} {x v} → Fits' ctx ρ → Gives' ρ x v → Holds (All-named ρ x) (unfoldingsOf f ctx v)
  unfoldings-right none F v = stops
  unfoldings-right (more f) {ctx} F v = and-then (folded-right f F v) λ where
    (neutral-is n rigid-is c) → yields (n ∷ [])
    (neutral-is n (unfolds-is {h} r) c) → and-then (either-way (Context.visible ctx h) (and-then (now means at r) (unfoldings-right f F)) (yields [])) λ ns → yields (n ∷ ns)
    (univ-is _) → yields []
    (pi-is _ _ _) → yields []
    (lam-is _ _) → yields []
    (sigma-is _ _ _) → yields []
    (tuple-is _ _ _) → yields []
    (path-is _ _ _ _ _) → yields []
    (along-is _ _) → yields []
    (dim-is _ _) → yields []
    (lazy-is _) → yields []

  -- Two uses of one definition, found among what the two values unfold to
  data Named-pair (ρ : World Γ) (x y : Entry Γ) : Maybe (Neutral × Neutral) → Set where
    no-pair : Named-pair ρ x y Nothing
    a-pair : ∀ {n m} → Named ρ x n → Named ρ y m → Named-pair ρ x y (Just (n , m))

  shared-right : ∀ f {ctx} {ρ : World Γ} {x y v w} → Fits' ctx ρ → Gives' ρ x v → Gives' ρ y w → Holds (Named-pair ρ x y) (sharedUse f ctx v w)
  shared-right f {ctx} {ρ} {x} {y} F v w = either-way (Context.attempts ctx == 0) (yields no-pair)
    (and-then (unfoldings-right f F w) λ {others} ms → and-then (unfoldings-right f F v) λ ns → yields (first-pair others ms ns))
    where
    kept : ∀ g {ms} → All-named ρ y ms → All-named ρ y (list-keepIf g ms)
    kept g [] = []
    kept g (_∷_ {m} h hs) with g m
    ... | True = h ∷ kept g hs
    ... | False = kept g hs
    among : ∀ {n} → Named ρ x n → ∀ {ms rest} → All-named ρ y ms → Named-pair ρ x y (list-head rest) → Named-pair ρ x y (list-head (list-map (λ m → (n , m)) ms ++ rest))
    among h [] r = r
    among h (m ∷ ms) r = a-pair h m
    first-pair : ∀ others {ns} → All-named ρ y others → All-named ρ x ns →
      Named-pair ρ x y (list-head (list-concatMap (λ n → list-map (λ m → (n , m)) (list-keepIf (sameDefinition n) others)) ns))
    first-pair others ms [] = no-pair
    first-pair others ms (_∷_ {n} h hs) = among h (kept (sameDefinition n) ms) (first-pair others ms hs)

  -- If the kernel finds two values of one type equal, or two types, they stand for the same.
  convert-right : ∀ f {ctx} {ρ : World Γ} {x y v w} → Fits' ctx ρ → Alike x y → Gives' ρ x v → Gives' ρ y w → Holds (Same-if x y) (convert f ctx v w)
  compared-right : ∀ f {ctx} {ρ : World Γ} {x y v w} → Fits' ctx ρ → Alike x y → Gives' ρ x v → Gives' ρ y w → Holds (Same-if x y) (compared f ctx v w)
  unfolded-same : ∀ f {ctx} {ρ : World Γ} {x y v w} → Fits' ctx ρ → Alike x y → Gives' ρ x v → Gives' ρ y w → Holds (Same-if x y) (convertUnfolded f ctx v w)
  closure-right : ∀ f {ctx} {ρ : World Γ} {A : Ty Γ i} {x y b c} → Fits' ctx ρ → Alike x y → Closure-is means at ρ b (body A x) → Closure-is means at ρ c (body A y) →
    Holds (Same-if x y) (convertClosure f ctx b c)
  line-right : ∀ f {ctx} {ρ : World Γ} {x y b c} → Fits' ctx ρ → Alike x y → Line-is means at ρ b x → Line-is means at ρ c y → Holds (Same-if x y) (convertLine f ctx b c)
  rigid-right : ∀ f {ctx} {ρ : World Γ} {x y v w} → Fits' ctx ρ → Alike x y → Gives' ρ x v → Gives' ρ y w → Holds (Same-if x y) (convertRigid f ctx v w)
  lam-left : ∀ f {ctx} {ρ : World Γ} {x y n b w} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm (Γ ▷ A) B} → Fits' ctx ρ → Alike x y →
    Closure-is means at ρ b (body A (element B t)) → x ≡ element (Π A B s) (lam {B = B} {s} t refl) → Gives' ρ y w → Holds (Same-if x y) (convertClosure f ctx b (convertRigid-clo n w))
  lam-right : ∀ f {ctx} {ρ : World Γ} {x y n b v} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm (Γ ▷ A) B} → Fits' ctx ρ → Alike x y → Gives' ρ x v →
    Closure-is means at ρ b (body A (element B t)) → y ≡ element (Π A B s) (lam {B = B} {s} t refl) → Holds (Same-if x y) (convertClosure f ctx (convertRigid-clo2 v n) b)
  -- The line of a path: its point at the new place
  line-of : Fuel → Context → Line → Value → Line
  line-of f ctx b w = lineBy ctx (λ c r → E.at f b c K.zero >>= λ u → E.at f b c K.one >>= λ v → pathApply f c w u v r)
  path-line : ∀ f {ctx} {ρ : World Γ} {b w} {A : Ty (Γ ▷I) i} {t : Tm (Γ ▷I) A} {s : Tm Γ (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl))} → Fits' ctx ρ →
    Line-is means at ρ b (element A t) → Gives' ρ (element (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) s) w → Line-is means at ρ (line-of f ctx b w) (Path-at s)
  along-left : ∀ f {ctx} {ρ : World Γ} {x y b w} {A : Ty (Γ ▷I) i} {t : Tm (Γ ▷I) A} → Fits' ctx ρ → Alike x y → Line-is means at ρ b (element A t) →
    x ≡ element (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) → Gives' ρ y w → Holds (Same-if x y) (convertLine f ctx b (line-of f ctx b w))
  along-right : ∀ f {ctx} {ρ : World Γ} {x y b v} {A : Ty (Γ ▷I) i} {t : Tm (Γ ▷I) A} → Fits' ctx ρ → Alike x y → Gives' ρ x v → Line-is means at ρ b (element A t) →
    y ≡ element (Path A (t [ ⟨ start ⟩I ] refl) (t [ ⟨ finish ⟩I ] refl)) (along t refl refl refl) → Holds (Same-if x y) (convertLine f ctx (line-of f ctx b v) b)
  tuple-left : ∀ f {ctx} {ρ : World Γ} {x y a b w} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} → Fits' ctx ρ → Alike x y →
    Gives' ρ (element A t) a → Gives' ρ (element (B [ ⟨ t ⟩ ]T) u) b → x ≡ element (Σ A B s) (pair {B = B} {s} t u refl) → Gives' ρ y w →
    Holds (Same-if x y) (E.first f ctx w >>= λ c → convert f ctx a c >>= λ r → if r then (E.second f ctx w >>= λ d → convert f ctx b d) else done False)
  tuple-right : ∀ f {ctx} {ρ : World Γ} {x y a b v} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} → Fits' ctx ρ → Alike x y → Gives' ρ x v →
    Gives' ρ (element A t) a → Gives' ρ (element (B [ ⟨ t ⟩ ]T) u) b → y ≡ element (Σ A B s) (pair {B = B} {s} t u refl) →
    Holds (Same-if x y) (E.first f ctx v >>= λ c → convert f ctx c a >>= λ r → if r then (E.second f ctx v >>= λ d → convert f ctx d b) else done False)
  neutral-right : ∀ f {ctx} {ρ : World Γ} {x y n m} → Fits' ctx ρ → Named ρ x n → Named ρ y m → Holds (Same-if x y) (convertNeutral f ctx n m)

  places-same : ∀ {ctx} {ρ : World Γ} {r s k l} → Fits' ctx ρ → Point-is ρ r k → Point-is ρ s l →
    K.sameInterval (K.restrict (Context.faces ctx) r) (K.restrict (Context.faces ctx) s) ≡ True → k ≡ l
  places-same {ctx = ctx} {ρ} {r} {s} F p' k t = trans (sym (point-at (restricted (Sure.known (F .holds)) p')))
    (trans (sameInterval-right (given ρ) (K.restrict (Context.faces ctx) r) (K.restrict (Context.faces ctx) s) t) (point-at (restricted (Sure.known (F .holds)) k)))

  at-part : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {t u : Tm Γ A} → t ≡ u → some-type (B [ ⟨ t ⟩ ]T) ≡ some-type (B [ ⟨ u ⟩ ]T)
  at-part refl = refl

  convert-right none F h v w = stops
  convert-right (more f) F h v w = and-then (folded-right f F v) λ v' → and-then (folded-right f F w) λ w' → compared-right f F h v' w'

  unfolded-same none F h v w = stops
  unfolded-same (more f) F h v w = and-then (shared-right f F v w) λ where
    no-pair → and-then (whnf-right means at f F v) λ v' → and-then (whnf-right means at f F w) λ w' → rigid-right f F h v' w'
    (a-pair n m) → either (neutral-right f (fits (F .outline) (F .unused) (F .holds) (F .globals-are)) n m)
      (and-then (whnf-right means at f F v) λ v' → and-then (whnf-right means at f F w) λ w' → rigid-right f (fits (F .outline) (F .unused) (F .holds) (F .globals-are)) h v' w')

  compared-right none F h v w = stops
  compared-right (more f) {ctx} F h v@(neutral-is {n} {u} n' _ _) w@(neutral-is {m} {z} m' _ _) =
    either-way (unfolds ctx (VNeutral n u) || unfolds ctx (VNeutral m z)) (either (neutral-right f (fits (F .outline) (F .unused) (F .holds) (F .globals-are)) n' m') (unfolded-same f F h v w)) (neutral-right f F n' m')
  compared-right (more f) F h v@(neutral-is _ _ _) w@(univ-is _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(neutral-is _ _ _) w@(pi-is _ _ _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(neutral-is _ _ _) w@(lam-is _ _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(neutral-is _ _ _) w@(sigma-is _ _ _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(neutral-is _ _ _) w@(tuple-is _ _ _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(neutral-is _ _ _) w@(path-is _ _ _ _ _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(neutral-is _ _ _) w@(along-is _ _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(neutral-is _ _ _) w@(dim-is _ _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(neutral-is _ _ _) w@(lazy-is _) = and-then (whnf-right means at f F v) λ v' → rigid-right f F h v' w
  compared-right (more f) F h v@(univ-is _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'
  compared-right (more f) F h v@(pi-is _ _ _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'
  compared-right (more f) F h v@(lam-is _ _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'
  compared-right (more f) F h v@(sigma-is _ _ _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'
  compared-right (more f) F h v@(tuple-is _ _ _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'
  compared-right (more f) F h v@(path-is _ _ _ _ _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'
  compared-right (more f) F h v@(along-is _ _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'
  compared-right (more f) F h v@(dim-is _ _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'
  compared-right (more f) F h v@(lazy-is _) w = and-then (whnf-right means at f F w) λ w' → rigid-right f F h v w'

  closure-right none F h b c = stops
  closure-right (more f) F h b c = and-then (opened-right f F b) λ v → and-then (opened-right f F c) λ w → convert-right f (inside _ F) h v w

  line-right none F h b c = stops
  line-right (more f) F h b c = and-then (opened-at f F b) λ v → and-then (opened-at f F c) λ w → convert-right f (insideI F) h v w

  neutral-right none F n m = stops
  neutral-right (more f) {ρ = ρ} F (var-is {n} e e') (var-is {m} d d') = yields λ t → sure (trans e' (trans (trans (sym e) (trans (cong ρ (same n m t)) d)) (sym d')))
  neutral-right (more f) {ctx} F (const-is {n} {ks} _ e) (const-is {m} {ls} _ d) = when (n == m) λ s → implied (λ h t → sure
    (trans e (trans (cong (moved ε) (trans (cong (λ n → means .entry n (chosen at ks)) (same n m s)) (cong (means .entry m) (Sure.known (h t))))) (sym d)))) (chosen-same at ctx ks ls)
  neutral-right (more f) F (app-is {s = s} n u e) (app-is {s = s'} m w d) = same-as (sym e) (sym d)
    (both (neutral-right f F n m) λ h → follows (Same.app-same (without-sides means at F) {s = s} {s' = s'} h) (convert-right f F (alike-at (Same.domain-same (without-sides means at F) {s = s} {s' = s'} h)) u w))
  neutral-right (more f) F (fst-is {s = s} n e) (fst-is {s = s'} m d) = same-as (sym e) (sym d) (follows (Same.first-same (without-sides means at F) {s = s} {s' = s'}) (neutral-right f F n m))
  neutral-right (more f) F (snd-is {s = s} n e) (snd-is {s = s'} m d) = same-as (sym e) (sym d) (follows (Same.second-same (without-sides means at F) {s = s} {s' = s'}) (neutral-right f F n m))
  neutral-right (more f) {ctx} {ρ} F (point-is {r = r} n u v p' e) (point-is {r = s} m w z k d) = same-as (sym e) (sym d)
    (when (K.sameInterval (K.restrict (Context.faces ctx) r) (K.restrict (Context.faces ctx) s)) λ t →
      follows (Same.point-same (without-sides means at F) (places-same F p' k t)) (neutral-right f F n m))
  neutral-right (more f) {ctx} {ρ} F (transp-is {a = a} {r} {u} {c = c} _ a' p' u' e) (transp-is {a = b} {q} {w} {c = c'} _ b' k w' d) = same-as (sym e) (sym d)
    (when (K.sameInterval (K.restrict (Context.faces ctx) r) (K.restrict (Context.faces ctx) q)) λ t → by a' b' (places-same F p' k t) c c' u' w')
    where
    by : ∀ {i j} {A : Ty (_ ▷I) i} {B : Ty (_ ▷I) j} {m m' t t'} → Line-is means at ρ a (type A) → Line-is means at ρ b (type B) → m ≡ m' → (c : Unchanging A m) (c' : Unchanging B m') →
      Gives' ρ (element (A [ ⟨ start ⟩I ]T) t) u → Gives' ρ (element (B [ ⟨ start ⟩I ]T) t') w → Holds (Same-if (carried-to A m c t) (carried-to B m' c' t')) (convertLine f ctx a b >>= λ r → if r then convert f ctx u w else done False)
    by {A = A} {B} {m} {m'} {t} a' b' k c c' u' w' = both (line-right f F (types A B refl refl) a' b') λ h → taken To (types-known {A = A} {B} h) (λ c' w' → follows (λ h → carried-same k (same-term h) c c') (convert-right f F alike u' w')) c' w'
      where
      To : Some-type _ → Set
      To (some-type B) = (c' : Unchanging B m') → ∀ {t'} → Gives' ρ (element (B [ ⟨ start ⟩I ]T) t') w → Holds (Same-if (carried-to A m c t) (carried-to B m' c' t')) (convert f ctx u w)
      carried-same : ∀ {m m' t t'} → m ≡ m' → t ≡ t' → (c : Unchanging A m) (c' : Unchanging A m') → carried-to A m c t ≡ carried-to A m' c' t'
      carried-same refl refl c c' = refl
  neutral-right (more f) F (var-is _ _) (const-is _ _) = different
  neutral-right (more f) F (var-is _ _) (app-is _ _ _) = different
  neutral-right (more f) F (var-is _ _) (fst-is _ _) = different
  neutral-right (more f) F (var-is _ _) (snd-is _ _) = different
  neutral-right (more f) F (var-is _ _) (point-is _ _ _ _ _) = different
  neutral-right (more f) F (const-is _ _) (var-is _ _) = different
  neutral-right (more f) F (const-is _ _) (app-is _ _ _) = different
  neutral-right (more f) F (const-is _ _) (fst-is _ _) = different
  neutral-right (more f) F (const-is _ _) (snd-is _ _) = different
  neutral-right (more f) F (const-is _ _) (point-is _ _ _ _ _) = different
  neutral-right (more f) F (app-is _ _ _) (var-is _ _) = different
  neutral-right (more f) F (app-is _ _ _) (const-is _ _) = different
  neutral-right (more f) F (app-is _ _ _) (fst-is _ _) = different
  neutral-right (more f) F (app-is _ _ _) (snd-is _ _) = different
  neutral-right (more f) F (app-is _ _ _) (point-is _ _ _ _ _) = different
  neutral-right (more f) F (fst-is _ _) (var-is _ _) = different
  neutral-right (more f) F (fst-is _ _) (const-is _ _) = different
  neutral-right (more f) F (fst-is _ _) (app-is _ _ _) = different
  neutral-right (more f) F (fst-is _ _) (snd-is _ _) = different
  neutral-right (more f) F (fst-is _ _) (point-is _ _ _ _ _) = different
  neutral-right (more f) F (snd-is _ _) (var-is _ _) = different
  neutral-right (more f) F (snd-is _ _) (const-is _ _) = different
  neutral-right (more f) F (snd-is _ _) (app-is _ _ _) = different
  neutral-right (more f) F (snd-is _ _) (fst-is _ _) = different
  neutral-right (more f) F (snd-is _ _) (point-is _ _ _ _ _) = different
  neutral-right (more f) F (point-is _ _ _ _ _) (var-is _ _) = different
  neutral-right (more f) F (point-is _ _ _ _ _) (const-is _ _) = different
  neutral-right (more f) F (point-is _ _ _ _ _) (app-is _ _ _) = different
  neutral-right (more f) F (point-is _ _ _ _ _) (fst-is _ _) = different
  neutral-right (more f) F (point-is _ _ _ _ _) (snd-is _ _) = different
  neutral-right (more f) F (transp-is _ _ _ _ _) (var-is _ _) = different
  neutral-right (more f) F (var-is _ _) (transp-is _ _ _ _ _) = different
  neutral-right (more f) F (transp-is _ _ _ _ _) (const-is _ _) = different
  neutral-right (more f) F (const-is _ _) (transp-is _ _ _ _ _) = different
  neutral-right (more f) F (transp-is _ _ _ _ _) (app-is _ _ _) = different
  neutral-right (more f) F (app-is _ _ _) (transp-is _ _ _ _ _) = different
  neutral-right (more f) F (transp-is _ _ _ _ _) (fst-is _ _) = different
  neutral-right (more f) F (fst-is _ _) (transp-is _ _ _ _ _) = different
  neutral-right (more f) F (transp-is _ _ _ _ _) (snd-is _ _) = different
  neutral-right (more f) F (snd-is _ _) (transp-is _ _ _ _ _) = different
  neutral-right (more f) F (transp-is _ _ _ _ _) (point-is _ _ _ _ _) = different
  neutral-right (more f) F (point-is _ _ _ _ _) (transp-is _ _ _ _ _) = different

  rigid-right none F h v w = stops
  rigid-right (more f) {ctx} F h (univ-is {l} e) (univ-is {k} d) =
    implied (λ h t → sure (trans e (trans (cong (λ i → type (U i)) (Sure.known (h t))) (sym d)))) (sameLevel-right at ctx l k)
  rigid-right (more f) {ctx} {ρ} F h (pi-is {b = b} {s = s} v b' e) (pi-is {b = c} {s = s'} w c' d) = same-as (sym e) (sym d) (by s s' v w b' c')
    where
    same-whole : ∀ {i j k k'} {A : Ty _ i} {B D : Ty (_ ▷ A) j} (s : k ≡ larger i j) (s' : k' ≡ larger i j) → B ≡ D → type (Π A B s) ≡ type (Π A D s')
    same-whole refl refl refl = refl
    by-second : ∀ {i j j' k k'} {A : Ty _ i} {B : Ty (_ ▷ A) j} {D : Ty (_ ▷ A) j'} (s : k ≡ larger i j) (s' : k' ≡ larger i j') → some-type B ≡ some-type D → type (Π A B s) ≡ type (Π A D s')
    by-second s s' refl = same-whole s s' refl
    by : ∀ {i j i' j' k k'} {A : Ty _ i} {B : Ty (_ ▷ A) j} {C : Ty _ i'} {D : Ty (_ ▷ C) j'} {v w} (s : k ≡ larger i j) (s' : k' ≡ larger i' j') → Gives' ρ (type A) v → Gives' ρ (type C) w →
      Closure-is means at ρ b (body A (type B)) → Closure-is means at ρ c (body C (type D)) →
      Holds (Same-if (type (Π A B s)) (type (Π C D s'))) (convert f ctx v w >>= λ r → if r then convertClosure f ctx b c else done False)
    by {j' = j'} {k' = k'} {A = A} {B} {C} s s' v w b' c' = both (convert-right f F (types A C refl refl) v w) λ h → taken To (types-known {A = A} {C} h)
        (λ {D} s' c' → follows (λ e → by-second s s' (types-known {A = B} {D} e)) (closure-right f F (types B D refl refl) b' c')) s' c'
      where
      To : Some-type _ → Set
      To (some-type {i'} C) = ∀ {D} (s' : k' ≡ larger i' j') → Closure-is means at ρ c (body C (type D)) → Holds (Same-if (type (Π A B s)) (type (Π C D s'))) (convertClosure f ctx b c)
  rigid-right (more f) {ctx} {ρ} F h (sigma-is {b = b} {s = s} v b' e) (sigma-is {b = c} {s = s'} w c' d) = same-as (sym e) (sym d) (by s s' v w b' c')
    where
    same-whole : ∀ {i j k k'} {A : Ty _ i} {B D : Ty (_ ▷ A) j} (s : k ≡ larger i j) (s' : k' ≡ larger i j) → B ≡ D → type (Σ A B s) ≡ type (Σ A D s')
    same-whole refl refl refl = refl
    by-second : ∀ {i j j' k k'} {A : Ty _ i} {B : Ty (_ ▷ A) j} {D : Ty (_ ▷ A) j'} (s : k ≡ larger i j) (s' : k' ≡ larger i j') → some-type B ≡ some-type D → type (Σ A B s) ≡ type (Σ A D s')
    by-second s s' refl = same-whole s s' refl
    by : ∀ {i j i' j' k k'} {A : Ty _ i} {B : Ty (_ ▷ A) j} {C : Ty _ i'} {D : Ty (_ ▷ C) j'} {v w} (s : k ≡ larger i j) (s' : k' ≡ larger i' j') → Gives' ρ (type A) v → Gives' ρ (type C) w →
      Closure-is means at ρ b (body A (type B)) → Closure-is means at ρ c (body C (type D)) →
      Holds (Same-if (type (Σ A B s)) (type (Σ C D s'))) (convert f ctx v w >>= λ r → if r then convertClosure f ctx b c else done False)
    by {j' = j'} {k' = k'} {A = A} {B} {C} s s' v w b' c' = both (convert-right f F (types A C refl refl) v w) λ h → taken To (types-known {A = A} {C} h)
        (λ {D} s' c' → follows (λ e → by-second s s' (types-known {A = B} {D} e)) (closure-right f F (types B D refl refl) b' c')) s' c'
      where
      To : Some-type _ → Set
      To (some-type {i'} C) = ∀ {D} (s' : k' ≡ larger i' j') → Closure-is means at ρ c (body C (type D)) → Holds (Same-if (type (Σ A B s)) (type (Σ C D s'))) (convertClosure f ctx b c)
  rigid-right (more f) {ctx} {ρ} F h (path-is {a = a} {u} {v} _ a' u' v' e) (path-is {a = b} {w} {z} _ b' w' z' d) = same-as (sym e) (sym d) (by a' b' u' v' w' z')
    where
    by : ∀ {i j} {A : Ty (_ ▷I) i} {s t} {B : Ty (_ ▷I) j} {s' t'} → Line-is means at ρ a (type A) → Line-is means at ρ b (type B) →
      Gives' ρ (element (A [ ⟨ start ⟩I ]T) s) u → Gives' ρ (element (A [ ⟨ finish ⟩I ]T) t) v → Gives' ρ (element (B [ ⟨ start ⟩I ]T) s') w → Gives' ρ (element (B [ ⟨ finish ⟩I ]T) t') z →
      Holds (Same-if (type (Path A s t)) (type (Path B s' t')))
        (convertLine f ctx a b >>= λ r → if r then (convert f ctx u w >>= λ r → if r then convert f ctx v z else done False) else done False)
    by {A = A} {s} {t} {B} a' b' u' v' w' z' = both (line-right f F (types A B refl refl) a' b') λ h → taken To (types-known {A = A} {B} h)
        (λ w' z' → both (convert-right f F alike u' w') λ h → follows (λ k → ends (same-term h) (same-term k)) (convert-right f F alike v' z')) w' z'
      where
      To : Some-type _ → Set
      To (some-type B) = ∀ {s' t'} → Gives' ρ (element (B [ ⟨ start ⟩I ]T) s') w → Gives' ρ (element (B [ ⟨ finish ⟩I ]T) t') z →
        Holds (Same-if (type (Path A s t)) (type (Path B s' t'))) (convert f ctx u w >>= λ r → if r then convert f ctx v z else done False)
      ends : ∀ {s' t'} → s ≡ s' → t ≡ t' → type (Path A s t) ≡ type (Path A s' t')
      ends refl refl = refl
  rigid-right (more f) {ctx} {ρ} F h (dim-is p' e) (dim-is k d) = yields λ t → sure (trans e (trans (cong place (places-same F p' k t)) (sym d)))
  rigid-right (more f) F h (neutral-is n _ _) (neutral-is m _ _) = neutral-right f F n m
  rigid-right (more f) F h (lam-is {s = s} b e) (lam-is {s = s'} c d) with has-left (Same.functions-are-apart (without-sides means at F) {s = s}) e h
  ... | has _ = same-as (sym e) refl (follows (lam-same {s = s}) (closure-right f F alike b (taken (Closure-is means at _ _) (function-parts (without-sides means at F) {s = s} {s' = s'} d) c)))
  rigid-right (more f) F h (lam-is {s = s} b e) w@(univ-is _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h (lam-is {s = s} b e) w@(pi-is _ _ _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h (lam-is {s = s} b e) w@(sigma-is _ _ _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h (lam-is {s = s} b e) w@(tuple-is _ _ _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h (lam-is {s = s} b e) w@(path-is _ _ _ _ _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h (lam-is {s = s} b e) w@(along-is _ _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h (lam-is {s = s} b e) w@(dim-is _ _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h (lam-is {s = s} b e) w@(neutral-is _ _ _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h (lam-is {s = s} b e) w@(lazy-is _) = lam-left f {s = s} F h b e w
  rigid-right (more f) F h v@(univ-is _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h v@(pi-is _ _ _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h v@(sigma-is _ _ _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h v@(tuple-is _ _ _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h v@(path-is _ _ _ _ _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h v@(along-is _ _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h v@(dim-is _ _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h v@(neutral-is _ _ _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h v@(lazy-is _) (lam-is {s = s} b e) = lam-right f {s = s} F h v b e
  rigid-right (more f) F h (along-is b e) w@(univ-is _) = along-left f F h b e w
  rigid-right (more f) F h (along-is b e) w@(pi-is _ _ _) = along-left f F h b e w
  rigid-right (more f) F h (along-is b e) w@(sigma-is _ _ _) = along-left f F h b e w
  rigid-right (more f) F h (along-is b e) w@(path-is _ _ _ _ _) = along-left f F h b e w
  rigid-right (more f) F h (along-is b e) w@(along-is _ _) = along-left f F h b e w
  rigid-right (more f) F h (along-is b e) w@(dim-is _ _) = along-left f F h b e w
  rigid-right (more f) F h (along-is b e) w@(neutral-is _ _ _) = along-left f F h b e w
  rigid-right (more f) F h (along-is b e) w@(lazy-is _) = along-left f F h b e w
  rigid-right (more f) F h v@(univ-is _) (along-is b e) = along-right f F h v b e
  rigid-right (more f) F h v@(pi-is _ _ _) (along-is b e) = along-right f F h v b e
  rigid-right (more f) F h v@(sigma-is _ _ _) (along-is b e) = along-right f F h v b e
  rigid-right (more f) F h v@(path-is _ _ _ _ _) (along-is b e) = along-right f F h v b e
  rigid-right (more f) F h v@(dim-is _ _) (along-is b e) = along-right f F h v b e
  rigid-right (more f) F h v@(neutral-is _ _ _) (along-is b e) = along-right f F h v b e
  rigid-right (more f) F h v@(lazy-is _) (along-is b e) = along-right f F h v b e
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(univ-is _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(pi-is _ _ _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(sigma-is _ _ _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(tuple-is _ _ _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(path-is _ _ _ _ _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(along-is _ _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(dim-is _ _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(neutral-is _ _ _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h (tuple-is {s = s} a b e) w@(lazy-is _) = tuple-left f {s = s} F h a b e w
  rigid-right (more f) F h v@(univ-is _) (tuple-is {s = s} a b e) = tuple-right f {s = s} F h v a b e
  rigid-right (more f) F h v@(pi-is _ _ _) (tuple-is {s = s} a b e) = tuple-right f {s = s} F h v a b e
  rigid-right (more f) F h v@(sigma-is _ _ _) (tuple-is {s = s} a b e) = tuple-right f {s = s} F h v a b e
  rigid-right (more f) F h v@(path-is _ _ _ _ _) (tuple-is {s = s} a b e) = tuple-right f {s = s} F h v a b e
  rigid-right (more f) F h v@(along-is _ _) (tuple-is {s = s} a b e) = tuple-right f {s = s} F h v a b e
  rigid-right (more f) F h v@(dim-is _ _) (tuple-is {s = s} a b e) = tuple-right f {s = s} F h v a b e
  rigid-right (more f) F h v@(neutral-is _ _ _) (tuple-is {s = s} a b e) = tuple-right f {s = s} F h v a b e
  rigid-right (more f) F h v@(lazy-is _) (tuple-is {s = s} a b e) = tuple-right f {s = s} F h v a b e
  rigid-right (more f) F h (univ-is _) (pi-is _ _ _) = different
  rigid-right (more f) F h (univ-is _) (sigma-is _ _ _) = different
  rigid-right (more f) F h (univ-is _) (path-is _ _ _ _ _) = different
  rigid-right (more f) F h (univ-is _) (dim-is _ _) = different
  rigid-right (more f) F h (univ-is _) (neutral-is _ _ _) = different
  rigid-right (more f) F h (univ-is _) (lazy-is _) = different
  rigid-right (more f) F h (pi-is _ _ _) (univ-is _) = different
  rigid-right (more f) F h (pi-is _ _ _) (sigma-is _ _ _) = different
  rigid-right (more f) F h (pi-is _ _ _) (path-is _ _ _ _ _) = different
  rigid-right (more f) F h (pi-is _ _ _) (dim-is _ _) = different
  rigid-right (more f) F h (pi-is _ _ _) (neutral-is _ _ _) = different
  rigid-right (more f) F h (pi-is _ _ _) (lazy-is _) = different
  rigid-right (more f) F h (sigma-is _ _ _) (univ-is _) = different
  rigid-right (more f) F h (sigma-is _ _ _) (pi-is _ _ _) = different
  rigid-right (more f) F h (sigma-is _ _ _) (path-is _ _ _ _ _) = different
  rigid-right (more f) F h (sigma-is _ _ _) (dim-is _ _) = different
  rigid-right (more f) F h (sigma-is _ _ _) (neutral-is _ _ _) = different
  rigid-right (more f) F h (sigma-is _ _ _) (lazy-is _) = different
  rigid-right (more f) F h (path-is _ _ _ _ _) (univ-is _) = different
  rigid-right (more f) F h (path-is _ _ _ _ _) (pi-is _ _ _) = different
  rigid-right (more f) F h (path-is _ _ _ _ _) (sigma-is _ _ _) = different
  rigid-right (more f) F h (path-is _ _ _ _ _) (dim-is _ _) = different
  rigid-right (more f) F h (path-is _ _ _ _ _) (neutral-is _ _ _) = different
  rigid-right (more f) F h (path-is _ _ _ _ _) (lazy-is _) = different
  rigid-right (more f) F h (dim-is _ _) (univ-is _) = different
  rigid-right (more f) F h (dim-is _ _) (pi-is _ _ _) = different
  rigid-right (more f) F h (dim-is _ _) (sigma-is _ _ _) = different
  rigid-right (more f) F h (dim-is _ _) (path-is _ _ _ _ _) = different
  rigid-right (more f) F h (dim-is _ _) (neutral-is _ _ _) = different
  rigid-right (more f) F h (dim-is _ _) (lazy-is _) = different
  rigid-right (more f) F h (neutral-is _ _ _) (univ-is _) = different
  rigid-right (more f) F h (neutral-is _ _ _) (pi-is _ _ _) = different
  rigid-right (more f) F h (neutral-is _ _ _) (sigma-is _ _ _) = different
  rigid-right (more f) F h (neutral-is _ _ _) (path-is _ _ _ _ _) = different
  rigid-right (more f) F h (neutral-is _ _ _) (dim-is _ _) = different
  rigid-right (more f) F h (neutral-is _ _ _) (lazy-is _) = different
  rigid-right (more f) F h (lazy-is _) (univ-is _) = different
  rigid-right (more f) F h (lazy-is _) (pi-is _ _ _) = different
  rigid-right (more f) F h (lazy-is _) (sigma-is _ _ _) = different
  rigid-right (more f) F h (lazy-is _) (path-is _ _ _ _ _) = different
  rigid-right (more f) F h (lazy-is _) (dim-is _ _) = different
  rigid-right (more f) F h (lazy-is _) (neutral-is _ _ _) = different
  rigid-right (more f) F h (lazy-is _) (lazy-is _) = different

  lam-left f {s = s} F h b e w with has-left (Same.functions-are-apart (without-sides means at F) {s = s}) e h
  ... | has _ = same-as (sym e) refl (follows (lam-same {s = s}) (closure-right f F alike b (applied-is {s = s} w refl)))
  lam-right f {s = s} F h v c d with has-right (Same.functions-are-apart (without-sides means at F) {s = s}) d h
  ... | has _ = same-as refl (sym d) (follows (λ e → sym (lam-same {s = s} (sym e))) (closure-right f F alike (applied-too-is {s = s} v refl) c))

  path-line f {ctx} {ρ} {b} {w} {A = A} {t} {s} F b' w' = abstracted-is (lazy-is (later means at
    (and-then (end-right f {k = start} F b' zero-point) λ u → and-then (end-right f {k = finish} F b' one-point) λ v →
      pathApply-right means at f (insideI F) (value-moves means at (past-place ρ (Context.level ctx) (free F)) w') u v (new-point (Context.level ctx))))) (through-same _) refl

  along-left f F h b e w with has-left (Same.paths-are-apart (without-sides means at F)) e h
  ... | has s = same-as (sym e) refl (follows along-same (line-right f F alike b (path-line f F b w)))
  along-right f F h v c d with has-right (Same.paths-are-apart (without-sides means at F)) d h
  ... | has s = same-as refl (sym d) (follows (λ e → sym (along-same (sym e))) (line-right f F alike (path-line f F c v) c))

  tuple-left f {B = B} {s} F h a b e w with has-left (Same.pairs-are-apart (without-sides means at F) {s = s}) e h
  ... | has _ = same-as (sym e) refl (and-then (first-right means at f {s = s} F w) λ w₁ → both (convert-right f F alike a w₁) λ k →
      and-then (second-right means at f {s = s} F w) λ w₂ → follows (pair-same {s = s} (same-term k)) (convert-right f F (alike-at (at-part {B = B} (same-term k))) b w₂))
  tuple-right f {B = B} {s} F h v c b d with has-right (Same.pairs-are-apart (without-sides means at F) {s = s}) d h
  ... | has _ = same-as refl (sym d) (and-then (first-right means at f {s = s} F v) λ v₁ → both (convert-right f F alike v₁ c) λ k →
      and-then (second-right means at f {s = s} F v) λ v₂ → follows (λ e → sym (pair-same {s = s} (sym (same-term k)) (sym e))) (convert-right f F (alike-at (at-part {B = B} (same-term k))) v₂ b))
