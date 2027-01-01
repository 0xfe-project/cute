module Kernel.CheckCorrect where

open import Equality
open import Fragment.Contexts
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Places
open import Fragment.Universes
open import Kernel.Heff hiding (Int; each)
import Kernel.Heff as Heff
open import Kernel.IntervalCorrect using (restrict-right)
open import Kernel.LevelCorrect using (level; highest-right; raised-right; variable-right; max-same; +-next; +-zero)
open import Kernel.Worlds
open import Kernel.Meanings
open import Kernel.Moves
open import Kernel.Parts
open import Kernel.EvalCorrect
open import Kernel.ConversionCorrect
import Kernel.Interval as K
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Value
open import Kernel.Eval hiding (second; Found)
import Kernel.Eval as E
open import Kernel.Conversion
open import Kernel.Check hiding (Entry)
import Kernel.Check as C

module _ (means : Definitions) (count : Nat) (at : Nat → Nat) where
  -- A term that is not covered. Either one of its parts has a form that the relation leaves out, or it is a type of functions or pairs whose
  -- two parts are in different universes. The kernel accepts the latter, but in the language here both parts are in one universe.
  -- Where nothing may bind a variable, types of functions and pairs are not covered either. Beyond-as is for a term that is checked against a type.
  data Beyond {Γ : Con} (S : Entries Γ) : Term → Set
  data Beyond-as {Γ : Con} (S : Entries Γ) : Term → {i : Nat} → Ty Γ i → Set

  data Beyond {Γ} S where
    transport-beyond : ∀ {n a r u} → Beyond S (Transp n a r u)
    composition-beyond : ∀ {n a bs u} → Beyond S (HComp n a bs u)
    glue-beyond : ∀ {l a bs} → Beyond S (Glue l a bs)
    glue-element-beyond : ∀ {a bs u} → Beyond S (GlueElement a bs u)
    unglue-beyond : ∀ {a u} → Beyond S (Unglue a u)
    data-beyond : ∀ {n ks ps} → Beyond S (Data n ks ps)
    constructor-beyond : ∀ {n ks c ps us rs} → Beyond S (Term.Con n ks c ps us rs)
    elimination-beyond : ∀ {n ks ps ns m bs u} → Beyond S (Elim n ks ps ns m bs u)
    functions-beyond : ∀ {n a b} → means .with-variables ≡ False → Beyond S (Pi n a b)
    pairs-beyond : ∀ {n a b} → means .with-variables ≡ False → Beyond S (Sigma n a b)
    numeral-beyond : ∀ {n k} → Beyond S (Numeral n k)
    mixed-functions : ∀ {n a b i j} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} → Term-is means count at S a (type A) → Term-is means count at (with-element A S) b (type B) →
      (i == j) ≡ False → Beyond S (Pi n a b)
    mixed-pairs : ∀ {n a b i j} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} → Term-is means count at S a (type A) → Term-is means count at (with-element A S) b (type B) →
      (i == j) ≡ False → Beyond S (Sigma n a b)
    in-domain : ∀ {n a b} → Beyond S a → Beyond S (Pi n a b)
    in-codomain : ∀ {n a b i} {A : Ty Γ i} → Term-is means count at S a (type A) → Beyond (with-element A S) b → Beyond S (Pi n a b)
    in-function : ∀ {o f u} → Beyond S f → Beyond S (App o f u)
    in-argument : ∀ {o f u i} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Π A B)} → Term-is means count at S f (element (Π A B) t) → Beyond-as S u A → Beyond S (App o f u)
    in-first-type : ∀ {n a b} → Beyond S a → Beyond S (Sigma n a b)
    in-second-type : ∀ {n a b i} {A : Ty Γ i} → Term-is means count at S a (type A) → Beyond (with-element A S) b → Beyond S (Sigma n a b)
    under-fst : ∀ {u} → Beyond S u → Beyond S (Fst u)
    under-snd : ∀ {u} → Beyond S u → Beyond S (Snd u)
    in-line : ∀ {n a u v} → Beyond (with-place S) a → Beyond S (PathP n a u v)
    in-start : ∀ {n a u v i} {A : Ty (Γ ▷I) i} → Term-is means count at (with-place S) a (type A) → Beyond-as S u (A [ ⟨ start ⟩I ]T) → Beyond S (PathP n a u v)
    in-finish : ∀ {n a u v i} {A : Ty (Γ ▷I) i} → Term-is means count at (with-place S) a (type A) → Beyond-as S v (A [ ⟨ finish ⟩I ]T) → Beyond S (PathP n a u v)
    in-path : ∀ {t u v r} → Beyond S t → Beyond S (PApp t u v r)
    in-start-of-path : ∀ {t u v r i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)} → Term-is means count at S t (element (Path A s e) w) → Beyond-as S u (A [ ⟨ start ⟩I ]T) → Beyond S (PApp t u v r)
    in-finish-of-path : ∀ {t u v r i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)} → Term-is means count at S t (element (Path A s e) w) → Beyond-as S v (A [ ⟨ finish ⟩I ]T) → Beyond S (PApp t u v r)
    in-let-type : ∀ {n a u b} → Beyond S a → Beyond S (Let n a u b)
    in-let-term : ∀ {n a u b i} {A : Ty Γ i} → Term-is means count at S a (type A) → Beyond-as S u A → Beyond S (Let n a u b)
    in-let-body : ∀ {n a u b i} {A : Ty Γ i} {t : Tm Γ A} → Term-is means count at S a (type A) → Term-is means count at S u (element A t) →
      Beyond (element A t ∷ S) b → Beyond S (Let n a u b)

  data Beyond-as {Γ} S where
    not-inferred : ∀ {t i} {C : Ty Γ i} → Beyond S t → Beyond-as S t C
    in-function-body : ∀ {n b i j} {C : Ty Γ j} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → some-type C ≡ some-type (Π A B) → Beyond-as (with-element A S) b B → Beyond-as S (Lam n b) C
    in-first : ∀ {a b i j} {C : Ty Γ j} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → some-type C ≡ some-type (Σ A B) → Beyond-as S a A → Beyond-as S (Tuple a b) C
    in-second : ∀ {a b i j} {C : Ty Γ j} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ A} → some-type C ≡ some-type (Σ A B) → Term-is means count at S a (element A t) →
      Beyond-as S b (B [ ⟨ t ⟩ ]T) → Beyond-as S (Tuple a b) C
    in-path-body : ∀ {n b i j} {C : Ty Γ j} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → some-type C ≡ some-type (Path A s e) →
      Beyond-as (with-place S) b A → Beyond-as S (PLam n b) C
    in-let-body-as : ∀ {n a u b i j} {C : Ty Γ j} {A : Ty Γ i} {t : Tm Γ A} → Term-is means count at S a (type A) → Term-is means count at S u (element A t) →
      Beyond-as (element A t ∷ S) b C → Beyond-as S (Let n a u b) C

  -- The term has the type A.
  data Checked {Γ : Con} (S : Entries Γ) (t : Term) {i : Nat} (A : Ty Γ i) : Set where
    beyond : Beyond-as S t A → Checked S t A
    checked : {u : Tm Γ A} → Term-is means count at S t (element A u) → Checked S t A

  -- The term is a type in the universe l.
  data In-universe {Γ : Con} (S : Entries Γ) (t : Term) (l : K.Level) : Set where
    beyond : Beyond S t → In-universe S t l
    a-type : {A : Ty Γ (level at l)} → Term-is means count at S t (type A) → In-universe S t l

  -- The term has the type that the value stands for.
  data Inferred {Γ : Con} (ρ : World Γ) (S : Entries Γ) (t : Term) (ty : Value) : Set where
    beyond : Beyond S t → Inferred ρ S t ty
    inferred : ∀ {i} {A : Ty Γ i} {u : Tm Γ A} → Term-is means count at S t (element A u) → Value-is means at ρ ty (type A) → Inferred ρ S t ty

  -- The types that the kernel keeps for the variables are the types of what they stand for.
  data Entries-are {Γ : Con} (ρ : World Γ) : List C.Entry → Entries Γ → Set where
    [] : Entries-are ρ [] []
    element-is : ∀ {a es S i} {A : Ty Γ i} {t : Tm Γ A} → Value-is means at ρ a (type A) → Entries-are ρ es S → Entries-are ρ (Element a ∷ es) (element A t ∷ S)
    place-is : ∀ {es S r} → Entries-are ρ es S → Entries-are ρ (Dimension ∷ es) (place r ∷ S)

  entries-move : {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} {es : List C.Entry} {S : Entries Γ} → Through ρ [] ρ' σ → Entries-are ρ es S → Entries-are ρ' es (seen σ S)
  entries-move h [] = []
  entries-move h (element-is a es) = element-is (value-moves means at h a) (entries-move h es)
  entries-move h (place-is es) = place-is (entries-move h es)

  data Found {Γ : Con} (ρ : World Γ) (S : Entries Γ) (n : Nat) : C.Entry → Set where
    found-element : ∀ {a i} {A : Ty Γ i} {t : Tm Γ A} → At S n (element A t) → Value-is means at ρ a (type A) → Found ρ S n (Element a)
    found-place : ∀ {r} → At S n (place r) → Found ρ S n Dimension

  entryAt-right : {ρ : World Γ} {es : List C.Entry} {S : Entries Γ} (n : Nat) → Entries-are ρ es S → Holds (Found ρ S n) (entryAt n es)
  entryAt-right n [] = refuses
  entryAt-right zero (element-is a es) = yields (found-element here a)
  entryAt-right zero (place-is es) = yields (found-place here)
  entryAt-right (suc n) (element-is a es) = implied later-one (entryAt-right n es)
    where
    later-one : ∀ {e} → Found _ _ n e → Found _ _ (suc n) e
    later-one (found-element h a) = found-element (there h) a
    later-one (found-place h) = found-place (there h)
  entryAt-right (suc n) (place-is es) = implied later-one (entryAt-right n es)
    where
    later-one : ∀ {e} → Found _ _ n e → Found _ _ (suc n) e
    later-one (found-element h a) = found-element (there h) a
    later-one (found-place h) = found-place (there h)

  seen-same : (S : Entries Γ) → seen id S ≡ S
  seen-same [] = refl
  seen-same (x ∷ S) = trans (cong (_∷ seen id S) (moved-id x)) (cong (x ∷_) (seen-same S))

  anyway : {A : Set} {P : A → Set} (m : Run A) → (∀ {x} → P x) → Holds P m
  anyway (done x) h = yields h
  anyway refused h = refuses
  anyway stuck h = stops

  as-checked : {S : Entries Γ} {t : Term} {x : Entry Γ} {A : Ty Γ i} → Has A x → Term-is means count at S t x → Checked S t A
  as-checked (has u) h = checked h

  as-universe : {S : Entries Γ} {t : Term} {x : Entry Γ} {l : K.Level} → Has (U (level at l)) x → Term-is means count at S t x → In-universe S t l
  as-universe (has u) h = a-type {A = El u} h

  -- An element of a type is an element of every type that is the same.
  retyped : {A : Ty Γ i} {B : Ty Γ j} {t : Tm Γ A} → some-type A ≡ some-type B → Has B (element A t)
  retyped {Γ = Γ} {A = A} {B} {t} e = taken To (sym e) has t
    where
    To : Some-type Γ → Set
    To (some-type A) = (t : Tm Γ A) → Has B (element A t)

  sure-if : {x y : Entry Γ} {m : Run Bool} → Holds (Same-if x y) m → Holds (λ _ → Sure (x ≡ y)) (m >>= λ b → require b)
  sure-if h = and-then h λ where
    {True} s → yields (s refl)
    {False} s → refuses

  on-type : {S : Entries Γ} {t : Term} {A : Ty Γ i} {B : Ty Γ j} {u : Tm Γ A} {P : Set} → some-type A ≡ some-type B → Term-is means count at S t (element A u) →
    (∀ {u'} → Term-is means count at S t (element B u') → P) → P
  on-type {S = S} {t} {B = B} {P = P} e h k = by (retyped e) h
    where
    by : ∀ {x} → Has B x → Term-is means count at S t x → P
    by (has u) h = k h

  path-ends : {A : Ty (Γ ▷I) i} {s s' : Tm Γ (A [ ⟨ start ⟩I ]T)} {e e' : Tm Γ (A [ ⟨ finish ⟩I ]T)} → element (A [ ⟨ start ⟩I ]T) s ≡ element (A [ ⟨ start ⟩I ]T) s' →
    element (A [ ⟨ finish ⟩I ]T) e ≡ element (A [ ⟨ finish ⟩I ]T) e' → some-type (Path A s e) ≡ some-type (Path A s' e')
  path-ends {A = A} h k = by (same-term h) (same-term k)
    where
    by : ∀ {s s' e e'} → s ≡ s' → e ≡ e' → some-type (Path A s e) ≡ some-type (Path A s' e')
    by refl refl = refl

  -- From here on, equal types are assumed to have equal parts in every context that the kernel reaches.
  module _ (parts : ∀ {Γ} → Reached (means .with-variables) Γ → Equal-parts-in Γ) where
    -- A scope of the kernel fits a context of the language: its variables stand for S.
    record Scope-is (s : Scope) (ρ : World Γ) (S : Entries Γ) : Set where
      field
        in-context : Fits-in means parts at (Scope.ctx s) ρ
        values-are : Values-are means at ρ (Environment.values (Scope.env s)) S
        levels-are : Sure (chosen at (Environment.levels (Scope.env s)) ≡ at)
        universes-are : Sure (Context.universes (Scope.ctx s) ≡ count)
        entries-are : Entries-are ρ (Scope.entries s) S
    open Scope-is

    seen-values : {s : Scope} {ρ : World Γ} {S : Entries Γ} → Scope-is s ρ S → Values-are means at ρ (Environment.values (Scope.env s)) (seen id S)
    seen-values {ρ = ρ} {S} F = taken (Values-are means at ρ _) (sym (seen-same S)) (F .values-are)

    evaluate-right : ∀ f {s} {ρ : World Γ} {S t x} → Scope-is s ρ S → Term-is means count at S t x → Holds (λ v → Value-is means at ρ v x) (evaluate f s t)
    evaluate-right f {x = x} F t = holds-as means parts at (moved-id x) (evaluated means parts at f (F .in-context) (seen-values F) (Sure.known (F .levels-are)) t)

    delayed-in : ∀ f {s} {ρ : World Γ} {S t x} → Scope-is s ρ S → Term-is means count at S t x → Holds (λ v → Value-is means at ρ v x) (delayed f (Scope.ctx s) (Scope.env s) t)
    delayed-in f {x = x} F t = holds-as means parts at (moved-id x) (delayed-right means parts at f (F .in-context) (seen-values F) (Sure.known (F .levels-are)) t)

    evaluateDim-right : ∀ f {s} {ρ : World Γ} {S t k} → Scope-is s ρ S → Term-is means count at S t (place k) → Holds (λ r → Sure (Point-is ρ r k)) (evaluateDim f s t)
    evaluateDim-right f F t = evalDim-right means parts at f (F .in-context) (seen-values F) (Sure.known (F .levels-are)) t

    lineIn-right : ∀ {s} {ρ : World Γ} {S t x} → Scope-is s ρ S → Term-is means count at (with-place S) t x → Line-is means at ρ (lineIn s t) x
    lineIn-right {x = x} F t = line-is (seen-values F) (Sure.known (F .levels-are)) t (sym (moved-id x))

    with-variable : ∀ {s a} {ρ : World Γ} {S} {A : Ty Γ i} → Variables means → Scope-is s ρ S → Value-is means at ρ a (type A) → Scope-is (binding s a) (ρ ▷[ Context.level (Scope.ctx s) ] A) (with-element A S)
    with-variable {s = s} {ρ = ρ} {A = A} n F a = record
      { in-context = fits (F .in-context .reached and-variable[ n ]) (inside means parts at A n (F .in-context) .fit)
      ; values-are = fresh-right means parts at {ctx = Scope.ctx s} {ρ} A ∷ values-move means at new (F .values-are)
      ; levels-are = F .levels-are
      ; universes-are = F .universes-are
      ; entries-are = element-is (value-moves means at new a) (entries-move new (F .entries-are)) }
      where new = past-element ρ (Context.level (Scope.ctx s)) A (free means parts at (F .in-context))

    with-new-place : ∀ {s} {ρ : World Γ} {S} → Scope-is s ρ S → Scope-is (bindingDim s) (ρ ▷I[ Context.level (Scope.ctx s) ]) (with-place S)
    with-new-place {s = s} {ρ = ρ} F = record
      { in-context = fits (F .in-context .reached and-place) (insideI means parts at (F .in-context) .fit)
      ; values-are = dim-is (new-point (Context.level (Scope.ctx s))) refl ∷ values-move means at new (F .values-are)
      ; levels-are = F .levels-are
      ; universes-are = F .universes-are
      ; entries-are = place-is (entries-move new (F .entries-are)) }
      where new = past-place ρ (Context.level (Scope.ctx s)) (free means parts at (F .in-context))

    with-definition : ∀ {s v a} {ρ : World Γ} {S} {A : Ty Γ i} {t : Tm Γ A} → Scope-is s ρ S → Value-is means at ρ v (element A t) → Value-is means at ρ a (type A) →
      Scope-is (defining s v (Element a)) ρ (element A t ∷ S)
    with-definition F v a = record { in-context = F .in-context ; values-are = v ∷ F .values-are ; levels-are = F .levels-are ; universes-are = F .universes-are ; entries-are = element-is a (F .entries-are) }

    -- Points
    data A-place (S : Entries Γ) (t : Term) : Set where
      a-place : ∀ {k} → Term-is means count at S t (place k) → A-place S t

    checkDim-right : ∀ {s} {ρ : World Γ} {S} (t : Term) → Scope-is s ρ S → Holds (λ _ → A-place S t) (checkDim s t)
    checkDim-right DimZero F = yields (a-place (start-is refl))
    checkDim-right DimOne F = yields (a-place (finish-is refl))
    checkDim-right (DimMeet a b) F = and-then (checkDim-right a F) λ where (a-place h) → implied (λ where (a-place k) → a-place (meet-is h k refl)) (checkDim-right b F)
    checkDim-right (DimJoin a b) F = and-then (checkDim-right a F) λ where (a-place h) → implied (λ where (a-place k) → a-place (join-is h k refl)) (checkDim-right b F)
    checkDim-right (DimNegate a) F = implied (λ where (a-place h) → a-place (opposite-is h refl)) (checkDim-right a F)
    checkDim-right (Var n) F = and-then (entryAt-right n (F .entries-are)) λ where
      (found-element h a) → refuses
      (found-place h) → yields (a-place (var-is h))
    checkDim-right (Univ _) F = refuses
    checkDim-right (Const _ _) F = refuses
    checkDim-right (Meta _) F = refuses
    checkDim-right (Pi _ _ _) F = refuses
    checkDim-right (Lam _ _) F = refuses
    checkDim-right (App _ _ _) F = refuses
    checkDim-right (Sigma _ _ _) F = refuses
    checkDim-right (Tuple _ _) F = refuses
    checkDim-right (Fst _) F = refuses
    checkDim-right (Snd _) F = refuses
    checkDim-right (PathP _ _ _ _) F = refuses
    checkDim-right (PLam _ _) F = refuses
    checkDim-right (PApp _ _ _ _) F = refuses
    checkDim-right (Transp _ _ _ _) F = refuses
    checkDim-right (HComp _ _ _ _) F = refuses
    checkDim-right (Glue _ _ _) F = refuses
    checkDim-right (GlueElement _ _ _) F = refuses
    checkDim-right (Unglue _ _) F = refuses
    checkDim-right (Data _ _ _) F = refuses
    checkDim-right (Term.Con _ _ _ _ _ _) F = refuses
    checkDim-right (Elim _ _ _ _ _ _ _) F = refuses
    checkDim-right (Numeral _ _) F = refuses
    checkDim-right (Let _ _ _ _) F = refuses

    globalNamed-right : ∀ {s} {ρ : World Γ} {S} n → Scope-is s ρ S → Holds (Global-is means at n) (globalNamed (Scope.ctx s) n)
    globalNamed-right {s = s} n F with map-lookup n (Context.globals (Scope.ctx s)) | F .in-context .fit .globals-are n
    ... | Nothing | g = refuses
    ... | Just _ | g = yields (g refl)

    required : ∀ b → Holds (λ _ → Sure (b ≡ True)) (require b)
    required True = yields (sure refl)
    required False = refuses

    inScope-right : ∀ {s} {ρ : World Γ} {S} l → Scope-is s ρ S → Holds (λ _ → Sure (Below count l)) (inScope s l)
    inScope-right {s = s} l F = and-then (required ((K.leastOf l >= 0) && list-all (λ k → k >= 0) (K.offsetsIn l))) λ _ →
      implied (λ e → sure (taken-at (Sure.known (F .universes-are)) (each-below (K.variablesIn l) (Sure.known e)))) (required _)
      where
      count' = Context.universes (Scope.ctx s)
      natural : ∀ {x y : Bool} v → (if v < 0 then x else y) ≡ y
      natural zero = refl
      natural (suc v) = refl
      each-below : ∀ vs → list-all (λ v → (if (v < 0) then Context.volatile (Scope.ctx s) else (v < count'))) vs ≡ True → list-all (λ v → v < count') vs ≡ True
      each-below [] e = refl
      each-below (v ∷ vs) e = trans (cong (λ b → b && list-all (λ v → v < count') vs) (sym (natural v))) (rest (if (v < 0) then Context.volatile (Scope.ctx s) else (v < count')) e)
        where
        rest : ∀ b → (b && list-all (λ v → (if (v < 0) then Context.volatile (Scope.ctx s) else (v < count'))) vs) ≡ True → (b && list-all (λ v → v < count') vs) ≡ True
        rest True e = each-below vs e
      taken-at : ∀ {k} → k ≡ count → list-all (λ v → v < k) (K.variablesIn l) ≡ True → Below count l
      taken-at refl e = e

    atLevels-right : ∀ {s} {ρ : World Γ} {S} n k ks → Scope-is s ρ S → Holds (λ _ → Sure (list-length ks ≡ k) × Sure (All-below count ks)) (atLevels s n k ks)
    atLevels-right {s = s} n k ks F = and-then (required (list-length ks == k)) λ e → implied (λ b → sure (same (list-length ks) k (Sure.known e)) , b) (all ks)
      where
      all : ∀ ks → Holds (λ _ → Sure (All-below count ks)) (Heff.each (inScope s) ks)
      all [] = yields (sure [])
      all (l ∷ ks) = and-then (inScope-right l F) λ b → implied (λ bs → sure (Sure.known b ∷ Sure.known bs)) (all ks)

    -- What checking a definition inside a term gives
    data Let-checked {Γ : Con} (ρ : World Γ) (S : Entries Γ) (a u : Term) (s : Scope) : Set where
      type-beyond : Beyond S a → Let-checked ρ S a u s
      term-beyond : ∀ {i} {A : Ty Γ i} → Term-is means count at S a (type A) → Beyond-as S u A → Let-checked ρ S a u s
      let-checked : ∀ {i} {A : Ty Γ i} {t : Tm Γ A} → Term-is means count at S a (type A) → Term-is means count at S u (element A t) → Scope-is s ρ (element A t ∷ S) → Let-checked ρ S a u s

    -- What checking a type and another one that depends on it gives
    data Formed {Γ : Con} (ρ : World Γ) (S : Entries Γ) (a b : Term) (ty : Value) : Set where
      no-variables : means .with-variables ≡ False → Formed ρ S a b ty
      domain-beyond : Beyond S a → Formed ρ S a b ty
      codomain-beyond : ∀ {i} {A : Ty Γ i} → Term-is means count at S a (type A) → Beyond (with-element A S) b → Formed ρ S a b ty
      mixed : ∀ {i j} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} → Term-is means count at S a (type A) → Term-is means count at (with-element A S) b (type B) → (i == j) ≡ False → Formed ρ S a b ty
      formed : ∀ {i} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → Term-is means count at S a (type A) → Term-is means count at (with-element A S) b (type B) → Variables means → Value-is means at ρ ty (type (U i)) → Formed ρ S a b ty

    -- What the kernel accepts has the type, unless it is not covered.
    universeOf-right : ∀ f {s} {ρ : World Γ} {S} (t : Term) → Scope-is s ρ S → Holds (In-universe S t) (universeOf f s t)
    infer-right : ∀ f {s} {ρ : World Γ} {S} (t : Term) → Scope-is s ρ S → Holds (Inferred ρ S t) (infer f s t)
    check-right : ∀ f {s} {ρ : World Γ} {S ty} {A : Ty Γ i} (t : Term) → Scope-is s ρ S → Value-is means at ρ ty (type A) → Holds (λ _ → Checked S t A) (check f s t ty)
    otherwise-right : ∀ f {s} {ρ : World Γ} {S ty} {A : Ty Γ i} (t : Term) → Scope-is s ρ S → Value-is means at ρ ty (type A) → Holds (λ _ → Checked S t A) (check-otherwise f s t ty)
    inferFormer-right : ∀ f {s} {ρ : World Γ} {S} (a b : Term) → Scope-is s ρ S → Holds (Formed ρ S a b) (inferFormer f s a b)
    checkLet-right : ∀ f {s} {ρ : World Γ} {S} (a u : Term) → Scope-is s ρ S → Holds (Let-checked ρ S a u) (checkLet f s a u)

    universeOf-right none t F = stops
    universeOf-right (more f) t F = and-then (infer-right f t F) λ where
      (beyond b) → anyway _ (beyond b)
      (inferred {A = A} h ty) → and-then (whnf-right means parts at f (F .in-context) ty) λ where
        (univ-is {l} e) → yields (as-universe {l = l} (retyped (types-known {A = A} {U (level at l)} e)) h)
        (pi-is _ _ _) → refuses
        (lam-is _ _) → refuses
        (sigma-is _ _ _) → refuses
        (tuple-is _ _ _) → refuses
        (path-is _ _ _ _) → refuses
        (along-is _ _) → refuses
        (dim-is _ _) → refuses
        (neutral-is _ _ _) → refuses
        (lazy-is _) → refuses

    infer-right none t F = stops
    infer-right (more f) (Var n) F = and-then (entryAt-right n (F .entries-are)) λ where
      (found-element h a) → yields (inferred (var-is h) a)
      (found-place h) → refuses
    infer-right (more f) {s} {ρ} {S} (Const n ks) F = and-then (globalNamed-right n F) λ where
        (defined-is {k} known ty _ _) → and-then (atLevels-right n k ks F) λ c → and-then (kept (ty (chosen at ks))) (named c known (ty (chosen at ks)))
        (assumed-is {k} known ty) → and-then (atLevels-right n k ks F) λ c → and-then (kept (ty (chosen at ks))) (named c known (ty (chosen at ks)))
        family-is → refuses
      where
      Kept : ∀ {k a} → Typed-by means n k a (chosen at ks) → Value → Set
      Kept (typed-by {A = A} _ _) v = Value-is means at ρ v (type (A [ ε ]T))
      kept : ∀ {k a} (ty : Typed-by means n k a (chosen at ks)) → Holds (Kept ty) (eval f (Scope.ctx s) (record { values = [] ; levels = ks }) a)
      kept (typed-by _ h) = evaluated means parts at f (F .in-context) [] refl h
      named : ∀ {k a v} → Sure (list-length ks ≡ k) × Sure (All-below count ks) → Sure (Known means n k) → (ty : Typed-by means n k a (chosen at ks)) → Kept ty v → Holds (Inferred ρ S (Const n ks)) (done v)
      named (c , b) known (typed-by e _) v = yields (inferred (const-is (known-at means (Sure.known c) (Sure.known known)) (Sure.known b) (cong (moved ε) (sym e))) v)
    infer-right (more f) {s} (Univ l) F = and-then (inScope-right l F) λ b →
      yields (inferred (univ-is (Sure.known b) refl) (univ-is (cong (λ i → type (U i)) (sym (trans (raised-right at 1 l) (trans (+-next _ 0) (cong suc (+-zero _))))))))
    infer-right (more f) (Pi n a b) F = implied (λ where
      (no-variables n) → beyond (functions-beyond n)
      (domain-beyond h) → beyond (in-domain h)
      (codomain-beyond {A = A} h k) → beyond (in-codomain {A = A} h k)
      (mixed {A = A} {B} h k e) → beyond (mixed-functions {A = A} {B} h k e)
      (formed {A = A} {B} h k n v) → inferred (pi-is {A = A} {B} n h k refl) v) (inferFormer-right f a b F)
    infer-right (more f) (Sigma n a b) F = implied (λ where
      (no-variables n) → beyond (pairs-beyond n)
      (domain-beyond h) → beyond (in-first-type h)
      (codomain-beyond {A = A} h k) → beyond (in-second-type {A = A} h k)
      (mixed {A = A} {B} h k e) → beyond (mixed-pairs {A = A} {B} h k e)
      (formed {A = A} {B} h k n v) → inferred (sigma-is {A = A} {B} n h k refl) v) (inferFormer-right f a b F)
    infer-right (more f) (App o t u) F = and-then (infer-right f t F) λ where
      (beyond b) → anyway _ (beyond (in-function b))
      (inferred {A = C} h ty) → and-then (whnf-right means parts at f (F .in-context) ty) λ where
        (pi-is {A = A} {B} a b e) → on-type (types-known {A = C} {Π A B} e) h λ h → and-then (check-right f u F a) λ where
          (beyond k) → anyway _ (beyond (in-argument h k))
          (checked k) → and-then (evaluate-right f F k) λ w → and-then (applyClo-right means parts at f b (through-same _) (F .in-context) _ w) λ v → yields (inferred (app-is h k refl) v)
        (univ-is _) → refuses
        (lam-is _ _) → refuses
        (sigma-is _ _ _) → refuses
        (tuple-is _ _ _) → refuses
        (path-is _ _ _ _) → refuses
        (along-is _ _) → refuses
        (dim-is _ _) → refuses
        (neutral-is _ _ _) → refuses
        (lazy-is _) → refuses
    infer-right (more f) (Fst u) F = and-then (infer-right f u F) λ where
      (beyond b) → anyway _ (beyond (under-fst b))
      (inferred {A = C} h ty) → and-then (whnf-right means parts at f (F .in-context) ty) λ where
        (sigma-is {A = A} {B} a b e) → on-type (types-known {A = C} {Σ A B} e) h λ h → yields (inferred (fst-is h refl) a)
        (univ-is _) → refuses
        (pi-is _ _ _) → refuses
        (lam-is _ _) → refuses
        (tuple-is _ _ _) → refuses
        (path-is _ _ _ _) → refuses
        (along-is _ _) → refuses
        (dim-is _ _) → refuses
        (neutral-is _ _ _) → refuses
        (lazy-is _) → refuses
    infer-right (more f) (Snd u) F = and-then (infer-right f u F) λ where
      (beyond b) → anyway _ (beyond (under-snd b))
      (inferred {A = C} h ty) → and-then (whnf-right means parts at f (F .in-context) ty) λ where
        (sigma-is {A = A} {B} a b e) → on-type (types-known {A = C} {Σ A B} e) h λ h → and-then (evaluate-right f F h) λ w →
          and-then (first-right means parts at f (F .in-context) w) λ w₁ → and-then (applyClo-right means parts at f b (through-same _) (F .in-context) _ w₁) λ v → yields (inferred (snd-is h refl) v)
        (univ-is _) → refuses
        (pi-is _ _ _) → refuses
        (lam-is _ _) → refuses
        (tuple-is _ _ _) → refuses
        (path-is _ _ _ _) → refuses
        (along-is _ _) → refuses
        (dim-is _ _) → refuses
        (neutral-is _ _ _) → refuses
        (lazy-is _) → refuses
    infer-right (more f) (PathP n a u v) F = and-then (universeOf-right f a (with-new-place F)) λ where
      (beyond b) → anyway _ (beyond (in-line b))
      (a-type {A} h) → and-then (and-then (at-right means parts at f (lineIn-right {x = type A} F h) (F .in-context) zero-point) λ w → check-right f u F w) λ where
        (beyond b) → anyway _ (beyond (in-start {A = A} h b))
        (checked k) → and-then (and-then (at-right means parts at f (lineIn-right {x = type A} F h) (F .in-context) one-point) λ w → check-right f v F w) λ where
          (beyond b) → yields (beyond (in-finish {A = A} h b))
          (checked l) → yields (inferred (path-is {A = A} h k l refl) (univ-is refl))
    infer-right (more f) {S = S} (PApp t u v r) F = and-then (infer-right f t F) λ where
      (beyond b) → anyway _ (beyond (in-path b))
      (inferred {A = C} h ty) → and-then (checkDim-right r F) λ where
        (a-place q) → and-then (whnf-right means parts at f (F .in-context) ty) λ where
          (path-is {A = A} {s} {e} a l m d) → on-type (types-known {A = C} {Path A s e} d) h λ h →
            and-then (and-then (applyLine-right means parts at f a (through-same _) (F .in-context) zero-point) λ w → check-right f u F w) λ where
              (beyond b) → anyway _ (beyond (in-start-of-path h b))
              (checked k) → and-then (and-then (applyLine-right means parts at f a (through-same _) (F .in-context) one-point) λ w → check-right f v F w) λ where
                (beyond b) → anyway _ (beyond (in-finish-of-path h b))
                (checked k') → and-then (and-then (evaluate-right f F k) λ w → sure-if (convert-right means parts at f (F .in-context) alike w l)) λ e₁ →
                  and-then (and-then (evaluate-right f F k') λ w → sure-if (convert-right means parts at f (F .in-context) alike w m)) λ e₂ →
                  and-then (evaluateDim-right f F q) λ p → and-then (applyLine-right means parts at f a (through-same _) (F .in-context) (Sure.known p)) λ w →
                  yields (inferred (point-is h (taken (Term-is means count at S u) (Sure.known e₁) k) (taken (Term-is means count at S v) (Sure.known e₂) k') q refl) w)
          (univ-is _) → refuses
          (pi-is _ _ _) → refuses
          (lam-is _ _) → refuses
          (sigma-is _ _ _) → refuses
          (tuple-is _ _ _) → refuses
          (along-is _ _) → refuses
          (dim-is _ _) → refuses
          (neutral-is _ _ _) → refuses
          (lazy-is _) → refuses
    infer-right (more f) (Let n a u b) F = and-then (checkLet-right f a u F) λ where
      (type-beyond h) → anyway _ (beyond (in-let-type h))
      (term-beyond {A = A} h k) → anyway _ (beyond (in-let-term {A = A} h k))
      (let-checked {A = A} h k F) → implied (λ where
        (beyond b) → beyond (in-let-body {A = A} h k b)
        (inferred l ty) → inferred (let-is {A = A} h k l) ty) (infer-right f b F)
    infer-right (more f) {s} t@(Transp _ _ _ _) F = anyway (infer (more f) s t) (beyond transport-beyond)
    infer-right (more f) {s} t@(HComp _ _ _ _) F = anyway (infer (more f) s t) (beyond composition-beyond)
    infer-right (more f) {s} t@(Glue _ _ _) F = anyway (infer (more f) s t) (beyond glue-beyond)
    infer-right (more f) {s} t@(GlueElement _ _ _) F = anyway (infer (more f) s t) (beyond glue-element-beyond)
    infer-right (more f) {s} t@(Unglue _ _) F = anyway (infer (more f) s t) (beyond unglue-beyond)
    infer-right (more f) {s} t@(Data _ _ _) F = anyway (infer (more f) s t) (beyond data-beyond)
    infer-right (more f) {s} t@(Term.Con _ _ _ _ _ _) F = anyway (infer (more f) s t) (beyond constructor-beyond)
    infer-right (more f) {s} t@(Elim _ _ _ _ _ _ _) F = anyway (infer (more f) s t) (beyond elimination-beyond)
    infer-right (more f) {s} t@(Numeral _ _) F = anyway (infer (more f) s t) (beyond numeral-beyond)
    infer-right (more f) (Meta _) F = refuses
    infer-right (more f) (Lam _ _) F = refuses
    infer-right (more f) (Tuple _ _) F = refuses
    infer-right (more f) (PLam _ _) F = refuses
    infer-right (more f) (DimZero) F = refuses
    infer-right (more f) (DimOne) F = refuses
    infer-right (more f) (DimMeet _ _) F = refuses
    infer-right (more f) (DimJoin _ _) F = refuses
    infer-right (more f) (DimNegate _) F = refuses

    inferFormer-right none a b F = stops
    inferFormer-right (more f) {s} {ρ} {S} a b F = covered (means .with-variables) refl
      where
      covered : ∀ r → means .with-variables ≡ r → Holds (Formed ρ S a b) (inferFormer (more f) s a b)
      covered False n = anyway _ (no-variables n)
      covered True n = and-then (universeOf-right f a F) λ where
          (beyond h) → anyway _ (domain-beyond h)
          {l} (a-type {A} h) → and-then (and-then (evaluate-right f F h) λ v → universeOf-right f b (with-variable {A = A} n F v)) λ where
            (beyond k) → yields (codomain-beyond {A = A} h k)
            {k} (a-type {B} h') → yields (by {A = A} {B} h h' (level at l == level at k) refl)
        where
        by : ∀ {l k A B} → Term-is means count at S a (type {i = level at l} A) → Term-is means count at (with-element A S) b (type {i = level at k} B) →
          ∀ r → (level at l == level at k) ≡ r → Formed ρ S a b (VUniv (K.highest l k))
        by {A = A} {B} h h' False e = mixed {A = A} {B} h h' e
        by {l} {k} {A} {B} h h' True e = taken (λ j → (B : Ty (_ ▷ A) j) → Term-is means count at (with-element A S) b (type B) → Formed ρ S a b (VUniv (K.highest l k))) (same (level at l) (level at k) e)
          (λ B h' → formed {A = A} {B} h h' n (univ-is (cong (λ i → type (U i)) (sym (trans (highest-right at l k) (trans (cong (max (level at l)) (sym (same (level at l) (level at k) e))) (max-same (level at l)))))))) B h'

    checkLet-right none a u F = stops
    checkLet-right (more f) a u F = and-then (universeOf-right f a F) λ where
      (beyond h) → anyway _ (type-beyond h)
      (a-type {A} h) → and-then (evaluate-right f F h) λ ty → and-then (check-right f {A = A} u F ty) λ where
        (beyond k) → anyway _ (term-beyond {A = A} h k)
        (checked k) → and-then (delayed-in f F k) λ v → yields (let-checked {A = A} h k (with-definition {A = A} F v ty))

    check-right none t F ty = stops
    check-right (more f) {A = C} (Lam n b) F ty = and-then (whnf-right means parts at f (F .in-context) ty) λ where
      (pi-is {A = A} {B} a c e) → and-then (opened-right means parts at (more f) (F .in-context) c) λ v → implied (λ where
        (beyond h) → beyond (in-function-body (types-known {A = C} {Π A B} e) h)
        (checked h) → as-checked (retyped (sym (types-known {A = C} {Π A B} e))) (lam-is (binds means c) h refl)) (check-right f b (with-variable (binds means c) F a) v)
      (univ-is _) → refuses
      (lam-is _ _) → refuses
      (sigma-is _ _ _) → refuses
      (tuple-is _ _ _) → refuses
      (path-is _ _ _ _) → refuses
      (along-is _ _) → refuses
      (dim-is _ _) → refuses
      (neutral-is _ _ _) → refuses
      (lazy-is _) → refuses
    check-right (more f) {A = C} (Tuple u v) F ty = and-then (whnf-right means parts at f (F .in-context) ty) λ where
      (sigma-is {A = A} {B} a b e) → and-then (check-right f u F a) λ where
        (beyond h) → anyway _ (beyond (in-first (types-known {A = C} {Σ A B} e) h))
        (checked h) → and-then (evaluate-right f F h) λ w → and-then (applyClo-right means parts at f b (through-same _) (F .in-context) _ w) λ c → implied (λ where
          (beyond k) → beyond (in-second (types-known {A = C} {Σ A B} e) h k)
          (checked k) → as-checked (retyped (sym (types-known {A = C} {Σ A B} e))) (tuple-is h k refl)) (check-right f v F c)
      (univ-is _) → refuses
      (pi-is _ _ _) → refuses
      (lam-is _ _) → refuses
      (tuple-is _ _ _) → refuses
      (path-is _ _ _ _) → refuses
      (along-is _ _) → refuses
      (dim-is _ _) → refuses
      (neutral-is _ _ _) → refuses
      (lazy-is _) → refuses
    check-right (more f) {A = C} (PLam n b) F ty = and-then (whnf-right means parts at f (F .in-context) ty) λ where
      (path-is {A = A} {s} {e} a l m d) → and-then (and-then (opened-at means parts at (more f) (F .in-context) a) λ v → check-right f b (with-new-place F) v) λ where
        (beyond h) → anyway _ (beyond (in-path-body (types-known {A = C} {Path A s e} d) h))
        (checked h) → and-then (and-then (at-right means parts at f (lineIn-right F h) (F .in-context) zero-point) λ w → sure-if (convert-right means parts at f (F .in-context) alike w l)) λ e₁ →
          and-then (at-right means parts at f (lineIn-right F h) (F .in-context) one-point) λ w → implied (λ e₂ →
            as-checked (retyped (trans (path-ends (Sure.known e₁) (Sure.known e₂)) (sym (types-known {A = C} {Path A s e} d)))) (along-is h refl)) (sure-if (convert-right means parts at f (F .in-context) alike w m))
      (univ-is _) → refuses
      (pi-is _ _ _) → refuses
      (lam-is _ _) → refuses
      (sigma-is _ _ _) → refuses
      (tuple-is _ _ _) → refuses
      (along-is _ _) → refuses
      (dim-is _ _) → refuses
      (neutral-is _ _ _) → refuses
      (lazy-is _) → refuses
    check-right (more f) (Let n a u b) F ty = and-then (checkLet-right f a u F) λ where
      (type-beyond h) → anyway _ (beyond (not-inferred (in-let-type h)))
      (term-beyond {A = A} h k) → anyway _ (beyond (not-inferred (in-let-term {A = A} h k)))
      (let-checked {A = A} h k F) → implied (λ where
        (beyond b) → beyond (in-let-body-as {A = A} h k b)
        (checked l) → checked (let-is {A = A} h k l)) (check-right f b F ty)
    check-right (more f) t@(Univ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Const _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Meta _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Pi _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(App _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Sigma _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Fst _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Snd _) F ty = otherwise-right f t F ty
    check-right (more f) t@(PathP _ _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(PApp _ _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Transp _ _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(HComp _ _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Glue _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(GlueElement _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Unglue _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Data _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Term.Con _ _ _ _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Elim _ _ _ _ _ _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Numeral _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(Var _) F ty = otherwise-right f t F ty
    check-right (more f) t@(DimZero) F ty = otherwise-right f t F ty
    check-right (more f) t@(DimOne) F ty = otherwise-right f t F ty
    check-right (more f) t@(DimMeet _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(DimJoin _ _) F ty = otherwise-right f t F ty
    check-right (more f) t@(DimNegate _) F ty = otherwise-right f t F ty

    otherwise-right none t F ty = stops
    otherwise-right (more f) {s} {ty = ty} {A = A} t F ty' = and-then (infer-right f t F) λ where
      (beyond h) → anyway _ (beyond (not-inferred h))
      {v} (inferred {A = C} h got) → and-then (convert-right means parts at f (F .in-context) (types C A refl refl) got ty') λ {b} same-if →
        if-holds b (λ e → yields (as-checked (retyped (types-known {A = C} {A} (Sure.known (same-if e)))) h)) λ _ →
          and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) v) unit) λ where
            {VUniv _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ where
              {VUniv _} _ → refuses
              {VPi _ _ _} _ → refuses
              {VLam _ _} _ → refuses
              {VSigma _ _ _} _ → refuses
              {VTuple _ _} _ → refuses
              {VPathP _ _ _ _} _ → refuses
              {VPLam _ _} _ → refuses
              {VDim _} _ → refuses
              {VGlue _ _ _} _ → refuses
              {VGlueElement _ _ _} _ → refuses
              {VData _ _ _} _ → refuses
              {VCon _ _ _ _ _ _} _ → refuses
              {VNumeral _ _} _ → refuses
              {VHComp _ _ _} _ → refuses
              {VNeutral _ _} _ → refuses
              {VLazy _} _ → refuses
            {VPi _ _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VLam _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VSigma _ _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VTuple _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VPathP _ _ _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VPLam _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VDim _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VGlue _ _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VGlueElement _ _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VData _ _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VCon _ _ _ _ _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VNumeral _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VHComp _ _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VNeutral _ _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
            {VLazy _} _ → and-then (anyway {P = λ _ → Unit} (whnf f (Scope.ctx s) ty) unit) λ _ → refuses
