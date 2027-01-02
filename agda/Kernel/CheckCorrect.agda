module Kernel.CheckCorrect where

open import Equality
open import Syntax.Contexts
open import Terms.TwoUniverses using (Π; lam; app; Πη; Σ; pair; part₁; part₂; pair-parts)
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Universes
open import Kernel.Heff hiding (Int; each)
import Kernel.Heff as Heff
import Agda.Builtin.Equality as Builtin
open import Kernel.IntervalCorrect using (cong₂; restrict-right; restrictFace-right; mergeFaces-right; module Meaning)
open import Kernel.LevelCorrect using (level; highest-right; raised-right; variable-right; max-larger; +-next; +-zero)
open import Terms.Larger using (larger)
open import Kernel.Worlds
open import Kernel.Meanings
open import Kernel.Moves
open import Kernel.Parts
open import Kernel.EvalCorrect hiding (inside; insideI; free)
open import Kernel.ConversionCorrect
import Kernel.Interval as K
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Covered
open import Kernel.Mentioned
open import Kernel.SolvedFaces
open import Kernel.LinesOnSolutions
open import Syntax.Faces
open import Syntax.Kan using (Unchanging)
open import Kernel.Value
open import Kernel.Eval hiding (second; Found)
import Kernel.Eval as E
open import Kernel.Conversion
open import Kernel.Check hiding (Entry)
import Kernel.Check as C

module _ (means : Definitions) (count : Nat) (at : Nat → Nat) where
  -- The term has the type A.
  data Checked {Γ : Con} (S : Entries Γ) (t : Term) {i : Nat} (A : Ty Γ i) : Set where
    checked : {u : Tm Γ A} → Term-is means count at S t (element A u) → Checked S t A

  -- The term is a type in the universe l.
  data In-universe {Γ : Con} (S : Entries Γ) (t : Term) (l : K.Level) : Set where
    a-type : {A : Ty Γ (level at l)} → Term-is means count at S t (type A) → In-universe S t l

  -- The term has the type that the value stands for.
  data Inferred {Γ : Con} (ρ : World Γ) (S : Entries Γ) (t : Term) (ty : Value) : Set where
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

  sure-where : {x y : Entry Γ} {m : Run Bool} → Holds (Same-if x y) m → Holds (λ _ → Sure (x ≡ y)) (m >>= λ b → if b then done unit else refused)
  sure-where h = and-then h λ where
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

  module _ where
    by-builtin : {A : Set} {x y : A} → x Builtin.≡ y → x ≡ y
    by-builtin Builtin.refl = refl

    -- Where a face holds, the context of the kernel with this face added fits the world.
    face-fits : ∀ {ctx} {ρ : World Γ} {f g} → Fits-in means at ctx ρ → (W : Where-it-holds ρ f) → K.restrictFace (Context.faces ctx) f ≡ Just g → Fits-in means at (under ctx g) (W .world)
    face-fits F W e .outline = W .made-of
    face-fits {ctx = ctx} F W e .unused = sure λ k → trans (W .everything (k + Context.level ctx)) (cong (moved (W .to-it)) (Sure.known (F .unused) k))
    face-fits {ctx = ctx} {f = f} {g} F W e .holds = sure (stands λ σ at' a →
      let known = F .holds .Sure.known .stands-for (W .to-it ∘ σ) at' (W .seen-from .places σ at' a)
      in trans (mergeFaces-right at' g (Context.faces ctx)) (cong₂ _∩_ (trans (cong (λ r → Meaning.faces at' (maybe [] (λ g → g ∷ []) r)) (sym e)) (trans (restrictFace-right at' (Context.faces ctx) f known) (W .face-holds .stands-for σ at' a))) known))
    face-fits F W e .globals-are = F .globals-are

    -- The kernel compares a line of types with the line that stays at its start.
    line-stays-right : ∀ f {s env a} {ρ : World Γ} {A : Ty (Γ ▷I) i} → Fits-in means at (Scope.ctx s) ρ → Line-is means at ρ (line env a) (type A) →
      Holds (Same-if (type A) (type (A [ pI ,I start ]T))) (sameLines f s (line env a) (infer-line a env))
    line-stays-right f {s} {env} {a} {ρ} {A} F l = and-then (opened-at means at f F l) λ v → and-then (start-at f) λ w →
      convert-right means at f (insideI means at F) (types A (A [ pI ,I start ]T) refl refl) v w
      where
      ctx = Scope.ctx s
      start-at : ∀ f → Holds (λ v → Value-is means at (ρ ▷I[ Context.level ctx ]) v (type (A [ pI ,I start ]T))) (E.at f (infer-line a env) (extendDim ctx) (freshDim ctx))
      start-at none = stops
      start-at (more none) = stops
      start-at (more (more f)) = at-right means at f (line-moves means at (past-place ρ (Context.level ctx) (free means at F)) l) (insideI means at F) zero-point

    -- So the line stays the same where the point is at the finish, if the kernel finds this on each solution.
    stays-right : ∀ f {s a r} {ρ : World Γ} {k} {A : Ty (Γ ▷I) i} → Fits-in means at (Scope.ctx s) ρ → Line-is means at ρ (lineIn s a) (type A) → Point-is ρ r k →
      Holds (λ _ → Sure (Unchanging A k)) (Heff.each (λ g → onFace s g λ t → sameLines f t (lineIn t a) (infer-line a (Scope.env t)) >>= λ b → if b then done unit else refused) (K.solutions r))
    stays-right f {s} {a} {r} {ρ} {A = A} F l p = implied (λ h → sure (unchanging-on-solutions {r = r} A p (Sure.known h))) (all (K.solutions r) (solutions-mentioned r (p .mentioned)))
      where
      step : K.Face → Run Unit
      step g = onFace s g λ t → sameLines f t (lineIn t a) (infer-line a (Scope.env t)) >>= λ b → if b then done unit else refused
      known-there : ∀ {Δ} (σ : Sub Δ _) → Meaning.face (λ n → given ρ n [ σ ]I) (Context.faces (Scope.ctx s)) ≡ finish
      known-there σ = F .holds .Sure.known .stands-for σ (λ n → given ρ n [ σ ]I) λ n e → cong (_[ σ ]I) (given-agrees ρ n e)
      never : ∀ g → K.restrictFace (Context.faces (Scope.ctx s)) g ≡ Nothing → start {_ ▷F Meaning.face (given ρ) g} ≡ finish
      never g e = trans (cong (λ x → Meaning.faces moved-there (maybe [] (λ g → g ∷ []) x)) (sym e)) (trans (restrictFace-right moved-there (Context.faces (Scope.ctx s)) g (known-there pF)) (trans (sym (face-moved (given ρ) pF g)) on-face))
        where moved-there = λ n → given ρ n [ pF {r = Meaning.face (given ρ) g} ]I
      on-one : ∀ g → Solved-world ρ g → Holds (λ _ → Sure (Stays-on (given ρ) A g)) (step g)
      on-one g W with K.restrictFace (Context.faces (Scope.ctx s)) g in e
      ... | Nothing = yields (sure (unchanging-nowhere {A = A} (never g (by-builtin e))))
      ... | Just g' = stays-in W
        where
        t = underFace s g'
        stays-in : Solved-world ρ g → Holds (λ _ → Sure (Stays-on (given ρ) A g)) (sameLines f t (lineIn t a) (infer-line a (Scope.env t)) >>= λ b → if b then done unit else refused)
        stays-in (holds-nowhere n) = anyway _ (sure (unchanging-nowhere {A = A} (n pF on-face)))
        stays-in (holds-in W) = implied (λ h → sure (unchanging-there {A = A} W (type-known {A = A [ W .to-it ↑I ]T} {A [ (W .to-it ∘ pI) ,I start ]T} (Sure.known h))))
          (sure-where (line-stays-right f {t} {Scope.env s} {a} {A = A [ W .to-it ↑I ]T} (face-fits F W (by-builtin e)) (line-moves means at (W .seen-from) l)))
      all : ∀ gs → Every (Mentions.Face-in (Places-of ρ)) gs → Holds (λ _ → Sure (Every (Stays-on (given ρ) A) gs)) (Heff.each step gs)
      all [] ms = yields (sure [])
      all (g ∷ gs) ms = and-then (on-one g (solve-world (F .outline) (first-of ms))) λ h → implied (λ hs → sure (Sure.known h ∷ Sure.known hs)) (all gs (rest-of ms))

    -- A scope of the kernel fits a context of the language: its variables stand for S.
    record Scope-is (s : Scope) (ρ : World Γ) (S : Entries Γ) : Set where
      field
        in-context : Fits-in means at (Scope.ctx s) ρ
        values-are : Values-are means at ρ (Environment.values (Scope.env s)) S
        levels-are : Sure (chosen at (Environment.levels (Scope.env s)) ≡ at)
        universes-are : Sure (Context.universes (Scope.ctx s) ≡ count)
        entries-are : Entries-are ρ (Scope.entries s) S
    open Scope-is

    seen-values : {s : Scope} {ρ : World Γ} {S : Entries Γ} → Scope-is s ρ S → Values-are means at ρ (Environment.values (Scope.env s)) (seen id S)
    seen-values {ρ = ρ} {S} F = taken (Values-are means at ρ _) (sym (seen-same S)) (F .values-are)

    evaluate-right : ∀ f {s} {ρ : World Γ} {S t x} → Scope-is s ρ S → Term-is means count at S t x → Holds (λ v → Value-is means at ρ v x) (evaluate f s t)
    evaluate-right f {x = x} F t = holds-as means at (moved-id x) (evaluated means at f (F .in-context) (seen-values F) (Sure.known (F .levels-are)) t)

    delayed-in : ∀ f {s} {ρ : World Γ} {S t x} → Scope-is s ρ S → Term-is means count at S t x → Holds (λ v → Value-is means at ρ v x) (delayed f (Scope.ctx s) (Scope.env s) t)
    delayed-in f {x = x} F t = holds-as means at (moved-id x) (delayed-right means at f (F .in-context) (seen-values F) (Sure.known (F .levels-are)) t)

    evaluateDim-right : ∀ f {s} {ρ : World Γ} {S t k} → Scope-is s ρ S → Term-is means count at S t (place k) → Holds (λ r → Sure (Point-is ρ r k)) (evaluateDim f s t)
    evaluateDim-right f F t = evalDim-right means at f (F .in-context) (seen-values F) (Sure.known (F .levels-are)) t

    lineIn-right : ∀ {s} {ρ : World Γ} {S t x} → Scope-is s ρ S → Term-is means count at (with-place S) t x → Line-is means at ρ (lineIn s t) x
    lineIn-right {x = x} F t = line-is (seen-values F) (Sure.known (F .levels-are)) t (sym (moved-id x))

    with-variable : ∀ {s a} {ρ : World Γ} {S} {A : Ty Γ i} → Scope-is s ρ S → Value-is means at ρ a (type A) → Scope-is (binding s a) (ρ ▷[ Context.level (Scope.ctx s) ] A) (with-element A S)
    with-variable {s = s} {ρ = ρ} {A = A} F a = record
      { in-context = inside means at A (F .in-context)
      ; values-are = fresh-right means at {ctx = Scope.ctx s} {ρ} A ∷ values-move means at new (F .values-are)
      ; levels-are = F .levels-are
      ; universes-are = F .universes-are
      ; entries-are = element-is (value-moves means at new a) (entries-move new (F .entries-are)) }
      where new = past-element ρ (Context.level (Scope.ctx s)) A (free means at (F .in-context))

    with-new-place : ∀ {s} {ρ : World Γ} {S} → Scope-is s ρ S → Scope-is (bindingDim s) (ρ ▷I[ Context.level (Scope.ctx s) ]) (with-place S)
    with-new-place {s = s} {ρ = ρ} F = record
      { in-context = insideI means at (F .in-context)
      ; values-are = dim-is (new-point (Context.level (Scope.ctx s))) refl ∷ values-move means at new (F .values-are)
      ; levels-are = F .levels-are
      ; universes-are = F .universes-are
      ; entries-are = place-is (entries-move new (F .entries-are)) }
      where new = past-place ρ (Context.level (Scope.ctx s)) (free means at (F .in-context))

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
    globalNamed-right {s = s} n F with map-lookup n (Context.globals (Scope.ctx s)) | F .in-context .globals-are n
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
      let-checked : ∀ {i} {A : Ty Γ i} {t : Tm Γ A} → Term-is means count at S a (type A) → Term-is means count at S u (element A t) → Scope-is s ρ (element A t ∷ S) → Let-checked ρ S a u s

    -- What checking a type and another one that depends on it gives
    data Formed {Γ : Con} (ρ : World Γ) (S : Entries Γ) (a b : Term) (ty : Value) : Set where
      formed : ∀ {i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} → k ≡ larger i j → Term-is means count at S a (type A) → Term-is means count at (with-element A S) b (type B) → Value-is means at ρ ty (type (U k)) → Formed ρ S a b ty

    covers = covered (means .uses)

    Covers : Term → Prop
    Covers t = covers t ≡ True

    -- What the kernel accepts has the type, if it is covered.
    universeOf-right : ∀ f {s} {ρ : World Γ} {S} (t : Term) → Covers t → Scope-is s ρ S → Holds (In-universe S t) (universeOf f s t)
    infer-right : ∀ f {s} {ρ : World Γ} {S} (t : Term) → Covers t → Scope-is s ρ S → Holds (Inferred ρ S t) (infer f s t)
    check-right : ∀ f {s} {ρ : World Γ} {S ty} {A : Ty Γ i} (t : Term) → Covers t → Scope-is s ρ S → Value-is means at ρ ty (type A) → Holds (λ _ → Checked S t A) (check f s t ty)
    otherwise-right : ∀ f {s} {ρ : World Γ} {S ty} {A : Ty Γ i} (t : Term) → Covers t → Scope-is s ρ S → Value-is means at ρ ty (type A) → Holds (λ _ → Checked S t A) (check-otherwise f s t ty)
    inferFormer-right : ∀ f {s} {ρ : World Γ} {S} (a b : Term) → Covers a → Covers b → Scope-is s ρ S → Holds (Formed ρ S a b) (inferFormer f s a b)
    checkLet-right : ∀ f {s} {ρ : World Γ} {S} (a u : Term) → Covers a → Covers u → Scope-is s ρ S → Holds (Let-checked ρ S a u) (checkLet f s a u)

    universeOf-right none t c F = stops
    universeOf-right (more f) t c F = and-then (infer-right f t c F) λ where
      (inferred {A = A} h ty) → and-then (whnf-right means at f (F .in-context) ty) λ where
        (univ-is {l} e) → yields (as-universe {l = l} (retyped (types-known {A = A} {U (level at l)} e)) h)
        (pi-is _ _ _) → refuses
        (lam-is _ _) → refuses
        (sigma-is _ _ _) → refuses
        (tuple-is _ _ _) → refuses
        (path-is _ _ _ _ _) → refuses
        (along-is _ _) → refuses
        (dim-is _ _) → refuses
        (neutral-is _ _ _) → refuses
        (lazy-is _) → refuses

    infer-right none t c F = stops
    infer-right (more f) (Var n) c F = and-then (entryAt-right n (F .entries-are)) λ where
      (found-element h a) → yields (inferred (var-is h) a)
      (found-place h) → refuses
    infer-right (more f) {s} {ρ} {S} (Const n ks) c F = and-then (globalNamed-right n F) λ where
        (defined-is {k} known ty _ _) → and-then (atLevels-right n k ks F) λ c → and-then (kept (ty (chosen at ks))) (named c known (ty (chosen at ks)))
        (assumed-is {k} known ty) → and-then (atLevels-right n k ks F) λ c → and-then (kept (ty (chosen at ks))) (named c known (ty (chosen at ks)))
        family-is → refuses
      where
      Kept : ∀ {k a} → Typed-by means n k a (chosen at ks) → Value → Set
      Kept (typed-by {A = A} _ _) v = Value-is means at ρ v (type (A [ ε ]T))
      kept : ∀ {k a} (ty : Typed-by means n k a (chosen at ks)) → Holds (Kept ty) (eval f (Scope.ctx s) (record { values = [] ; levels = ks }) a)
      kept (typed-by _ h) = evaluated means at f (F .in-context) [] refl h
      named : ∀ {k a v} → Sure (list-length ks ≡ k) × Sure (All-below count ks) → Sure (Known means n k) → (ty : Typed-by means n k a (chosen at ks)) → Kept ty v → Holds (Inferred ρ S (Const n ks)) (done v)
      named (c , b) known (typed-by e _) v = yields (inferred (const-is (known-at means (Sure.known c) (Sure.known known)) (Sure.known b) (cong (moved ε) (sym e))) v)
    infer-right (more f) {s} (Univ l) c F = and-then (inScope-right l F) λ b →
      yields (inferred (univ-is (Sure.known b) refl) (univ-is (cong (λ i → type (U i)) (sym (trans (raised-right at 1 l) (trans (+-next _ 0) (cong suc (+-zero _))))))))
    infer-right (more f) (Pi n a b) c F = implied (λ where
      (formed {A = A} {B} s h k v) → inferred (pi-is {A = A} {B} {s} h k refl) v) (inferFormer-right f a b (left-part (covers a) c) (right-part (covers a) c) F)
    infer-right (more f) (Sigma n a b) c F = implied (λ where
      (formed {A = A} {B} s h k v) → inferred (sigma-is {A = A} {B} {s} h k refl) v) (inferFormer-right f a b (left-part (covers a) c) (right-part (covers a) c) F)
    infer-right (more f) (App o t u) c F = and-then (infer-right f t (left-part (covers t) c) F) λ where
      (inferred {A = C} h ty) → and-then (whnf-right means at f (F .in-context) ty) λ where
        (pi-is {A = A} {B} {s} a b e) → on-type (types-known {A = C} {Π A B s} e) h λ h → and-then (check-right f u (right-part (covers t) c) F a) λ where
          (checked k) → and-then (evaluate-right f F k) λ w → and-then (applyClo-right means at f b (through-same _) (F .in-context) _ w) λ v → yields (inferred (app-is {s = s} h k refl) v)
        (univ-is _) → refuses
        (lam-is _ _) → refuses
        (sigma-is _ _ _) → refuses
        (tuple-is _ _ _) → refuses
        (path-is _ _ _ _ _) → refuses
        (along-is _ _) → refuses
        (dim-is _ _) → refuses
        (neutral-is _ _ _) → refuses
        (lazy-is _) → refuses
    infer-right (more f) (Fst u) c F = and-then (infer-right f u c F) λ where
      (inferred {A = C} h ty) → and-then (whnf-right means at f (F .in-context) ty) λ where
        (sigma-is {A = A} {B} {s} a b e) → on-type (types-known {A = C} {Σ A B s} e) h λ h → yields (inferred (fst-is {s = s} h refl) a)
        (univ-is _) → refuses
        (pi-is _ _ _) → refuses
        (lam-is _ _) → refuses
        (tuple-is _ _ _) → refuses
        (path-is _ _ _ _ _) → refuses
        (along-is _ _) → refuses
        (dim-is _ _) → refuses
        (neutral-is _ _ _) → refuses
        (lazy-is _) → refuses
    infer-right (more f) (Snd u) c F = and-then (infer-right f u c F) λ where
      (inferred {A = C} h ty) → and-then (whnf-right means at f (F .in-context) ty) λ where
        (sigma-is {A = A} {B} {s} a b e) → on-type (types-known {A = C} {Σ A B s} e) h λ h → and-then (evaluate-right f F h) λ w →
          and-then (first-right means at f {s = s} (F .in-context) w) λ w₁ → and-then (applyClo-right means at f b (through-same _) (F .in-context) _ w₁) λ v → yields (inferred (snd-is {s = s} h refl) v)
        (univ-is _) → refuses
        (pi-is _ _ _) → refuses
        (lam-is _ _) → refuses
        (tuple-is _ _ _) → refuses
        (path-is _ _ _ _ _) → refuses
        (along-is _ _) → refuses
        (dim-is _ _) → refuses
        (neutral-is _ _ _) → refuses
        (lazy-is _) → refuses
    infer-right (more f) (PathP n a u v) d F = and-then (universeOf-right f a (left-part (covers a) c') (with-new-place F)) λ where
      (a-type {A} h) → and-then (and-then (at-right means at f (lineIn-right {x = type A} F h) (F .in-context) zero-point) λ w → check-right f u (left-part (covers u) (right-part (covers a) c')) F w) λ where
        (checked k) → and-then (and-then (at-right means at f (lineIn-right {x = type A} F h) (F .in-context) one-point) λ w → check-right f v (right-part (covers u) (right-part (covers a) c')) F w) λ where
          (checked l) → yields (inferred (path-is {A = A} (paths-allowed (means .uses) (left-part (has-paths (means .uses)) d)) h k l refl) (univ-is refl))
     where c' = right-part (has-paths (means .uses)) d
    infer-right (more f) {S = S} (PApp t u v r) c F = and-then (infer-right f t (left-part (covers t) c) F) λ where
      (inferred {A = C} h ty) → and-then (checkDim-right r F) λ where
        (a-place q) → and-then (whnf-right means at f (F .in-context) ty) λ where
          (path-is {A = A} {s} {e} _ a l m d) → on-type (types-known {A = C} {Path A s e} d) h λ h →
            and-then (and-then (applyLine-right means at f a (through-same _) (F .in-context) zero-point) λ w → check-right f u (left-part (covers u) (right-part (covers t) c)) F w) λ where
              (checked k) → and-then (and-then (applyLine-right means at f a (through-same _) (F .in-context) one-point) λ w → check-right f v (left-part (covers v) (right-part (covers u) (right-part (covers t) c))) F w) λ where
                (checked k') → and-then (and-then (evaluate-right f F k) λ w → sure-if (convert-right means at f (F .in-context) alike w l)) λ e₁ →
                  and-then (and-then (evaluate-right f F k') λ w → sure-if (convert-right means at f (F .in-context) alike w m)) λ e₂ →
                  and-then (evaluateDim-right f F q) λ p → and-then (applyLine-right means at f a (through-same _) (F .in-context) (Sure.known p)) λ w →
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
    infer-right (more f) (Transp n a r u) c F = and-then (universeOf-right f a (left-part (covers a) (right-part (has-transport (means .uses)) c)) (with-new-place F)) λ where
      (a-type {A} h) → and-then (checkDim-right r F) λ where
        (a-place q) → and-then (and-then (evaluateDim-right f F q) λ {p'} p → stays-right f {a = a} {r = p'} {A = A} (F .in-context) (lineIn-right {x = type A} F h) (Sure.known p)) λ stays →
          and-then (and-then (at-right means at f (lineIn-right {x = type A} F h) (F .in-context) zero-point) λ w → check-right f u (right-part (covers r) (right-part (covers a) (right-part (has-transport (means .uses)) c))) F w) λ where
            (checked k) → and-then (at-right means at f (lineIn-right {x = type A} F h) (F .in-context) one-point) λ w →
              yields (inferred (transp-is {A = A} {c = Sure.known stays} (transport-allowed (means .uses) (left-part (has-transport (means .uses)) c)) h q k refl) w)
    infer-right (more f) (Let n a u b) c F = and-then (checkLet-right f a u (left-part (covers a) c) (left-part (covers u) (right-part (covers a) c)) F) λ where
      (let-checked {A = A} h k F) → implied (λ where
        (inferred l ty) → inferred (let-is {A = A} h k l) ty) (infer-right f b (right-part (covers u) (right-part (covers a) c)) F)
    infer-right (more f) (HComp _ _ _ _) () F
    infer-right (more f) (Glue _ _ _) () F
    infer-right (more f) (GlueElement _ _ _) () F
    infer-right (more f) (Unglue _ _) () F
    infer-right (more f) (Data _ _ _) () F
    infer-right (more f) (Term.Con _ _ _ _ _ _) () F
    infer-right (more f) (Elim _ _ _ _ _ _ _) () F
    infer-right (more f) (Numeral _ _) () F
    infer-right (more f) (Meta _) c F = refuses
    infer-right (more f) (Lam _ _) c F = refuses
    infer-right (more f) (Tuple _ _) c F = refuses
    infer-right (more f) (PLam _ _) c F = refuses
    infer-right (more f) (DimZero) c F = refuses
    infer-right (more f) (DimOne) c F = refuses
    infer-right (more f) (DimMeet _ _) c F = refuses
    infer-right (more f) (DimJoin _ _) c F = refuses
    infer-right (more f) (DimNegate _) c F = refuses

    inferFormer-right none a b c d F = stops
    inferFormer-right (more f) {s} {ρ} {S} a b c d F = and-then (universeOf-right f a c F) λ where
      {l} (a-type {A} h) → and-then (and-then (evaluate-right f F h) λ v → universeOf-right f b d (with-variable {A = A} F v)) λ where
        {k} (a-type {B} h') → yields (formed {A = A} {B} refl h h' (univ-is (cong (λ i → type (U i)) (sym (trans (highest-right at l k) (max-larger (level at l) (level at k)))))))

    checkLet-right none a u c d F = stops
    checkLet-right (more f) a u c d F = and-then (universeOf-right f a c F) λ where
      (a-type {A} h) → and-then (evaluate-right f F h) λ ty → and-then (check-right f {A = A} u d F ty) λ where
        (checked k) → and-then (delayed-in f F k) λ v → yields (let-checked {A = A} h k (with-definition {A = A} F v ty))

    check-right none t c F ty = stops
    check-right (more f) {A = C} (Lam n b) c F ty = and-then (whnf-right means at f (F .in-context) ty) λ where
      (pi-is {A = A} {B} {s} a d e) → and-then (opened-right means at (more f) (F .in-context) d) λ v → implied (λ where
        (checked h) → as-checked (retyped (sym (types-known {A = C} {Π A B s} e))) (lam-is {s = s} h refl)) (check-right f b c (with-variable F a) v)
      (univ-is _) → refuses
      (lam-is _ _) → refuses
      (sigma-is _ _ _) → refuses
      (tuple-is _ _ _) → refuses
      (path-is _ _ _ _ _) → refuses
      (along-is _ _) → refuses
      (dim-is _ _) → refuses
      (neutral-is _ _ _) → refuses
      (lazy-is _) → refuses
    check-right (more f) {A = C} (Tuple u v) c F ty = and-then (whnf-right means at f (F .in-context) ty) λ where
      (sigma-is {A = A} {B} {s} a b e) → and-then (check-right f u (left-part (covers u) c) F a) λ where
        (checked h) → and-then (evaluate-right f F h) λ w → and-then (applyClo-right means at f b (through-same _) (F .in-context) _ w) λ d → implied (λ where
          (checked k) → as-checked (retyped (sym (types-known {A = C} {Σ A B s} e))) (tuple-is {s = s} h k refl)) (check-right f v (right-part (covers u) c) F d)
      (univ-is _) → refuses
      (pi-is _ _ _) → refuses
      (lam-is _ _) → refuses
      (tuple-is _ _ _) → refuses
      (path-is _ _ _ _ _) → refuses
      (along-is _ _) → refuses
      (dim-is _ _) → refuses
      (neutral-is _ _ _) → refuses
      (lazy-is _) → refuses
    check-right (more f) {A = C} (PLam n b) c F ty = and-then (whnf-right means at f (F .in-context) ty) λ where
      (path-is {A = A} {s} {e} _ a l m d) → and-then (and-then (opened-at means at (more f) (F .in-context) a) λ v → check-right f b c (with-new-place F) v) λ where
        (checked h) → and-then (and-then (at-right means at f (lineIn-right F h) (F .in-context) zero-point) λ w → sure-if (convert-right means at f (F .in-context) alike w l)) λ e₁ →
          and-then (at-right means at f (lineIn-right F h) (F .in-context) one-point) λ w → implied (λ e₂ →
            as-checked (retyped (trans (path-ends (Sure.known e₁) (Sure.known e₂)) (sym (types-known {A = C} {Path A s e} d)))) (along-is h refl)) (sure-if (convert-right means at f (F .in-context) alike w m))
      (univ-is _) → refuses
      (pi-is _ _ _) → refuses
      (lam-is _ _) → refuses
      (sigma-is _ _ _) → refuses
      (tuple-is _ _ _) → refuses
      (along-is _ _) → refuses
      (dim-is _ _) → refuses
      (neutral-is _ _ _) → refuses
      (lazy-is _) → refuses
    check-right (more f) (Let n a u b) c F ty = and-then (checkLet-right f a u (left-part (covers a) c) (left-part (covers u) (right-part (covers a) c)) F) λ where
      (let-checked {A = A} h k F) → implied (λ where
        (checked l) → checked (let-is {A = A} h k l)) (check-right f b (right-part (covers u) (right-part (covers a) c)) F ty)
    check-right (more f) t@(Univ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Const _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Meta _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Pi _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(App _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Sigma _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Fst _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Snd _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(PathP _ _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(PApp _ _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Transp _ _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(HComp _ _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Glue _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(GlueElement _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Unglue _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Data _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Term.Con _ _ _ _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Elim _ _ _ _ _ _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Numeral _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(Var _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(DimZero) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(DimOne) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(DimMeet _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(DimJoin _ _) c F ty = otherwise-right f t c F ty
    check-right (more f) t@(DimNegate _) c F ty = otherwise-right f t c F ty

    otherwise-right none t c F ty = stops
    otherwise-right (more f) {s} {ty = ty} {A = A} t c F ty' = and-then (infer-right f t c F) λ where
      {v} (inferred {A = C} h got) → and-then (convert-right means at f (F .in-context) (types C A refl refl) got ty') λ {b} same-if →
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
