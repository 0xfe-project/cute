module Kernel.EvalCorrect where

open import Equality
open import Syntax.Contexts
open import Terms.TwoUniverses using (Π; lam; app; Πη; Σ; pair; part₁; part₂; pair-parts)
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Kan using (Unchanging; unchanging-at; transp)
open import Syntax.Universes
open import Kernel.Heff hiding (Int; each)
open import Kernel.IntervalCorrect hiding (within; +-next)
open import Kernel.LevelCorrect using (level; instantiated-right; +-next; +-zero)
open import Terms.Larger using (larger)
open import Kernel.Worlds
open import Kernel.Mentioned
open import Kernel.SolvedFaces using (Outlined; outlined-faceless; outlined-element; outlined-place)
open import Kernel.Meanings
open import Kernel.Covered using (Uses; With-paths; With-transport; with-paths; with-transport)
open import Kernel.Moves
open import Kernel.Parts
open import Kernel.Carried
open import Kernel.PartsStay using (functions-stay-in; pairs-stay-in)
open import Terms.CarriedAlong using (carried-back; back-unchanging)
import Terms.CarriedFunctionsApplied as Functions
import Terms.CarriedPairParts as Pairs
open import Terms.CarriedFunctionsApplied using (parts; Unchanging-parts; first-unchanging)
open import Terms.CarriedPairParts using (carried-forth; forth-unchanging)
import Kernel.Interval as K
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Value
open import Kernel.Eval hiding (second)
import Kernel.Eval as E

-- If a program comes to a result, the result has the property. Nothing is said about a program that aborts or runs out of fuel.
data Holds {A : Set} (P : A → Set) : Run A → Set where
  yields : ∀ {x} → P x → Holds P (done x)
  refuses : Holds P refused
  stops : Holds P stuck

and-then : {A B : Set} {P : A → Set} {Q : B → Set} {m : Run A} {f : A → Run B} → Holds P m → (∀ {x} → P x → Holds Q (f x)) → Holds Q (m >>= f)
and-then (yields p) h = h p
and-then refuses h = refuses
and-then stops h = stops

if-holds : {A : Set} {P : A → Set} {x y : Run A} (b : Bool) → (b ≡ True → Holds P x) → (b ≡ False → Holds P y) → Holds P (if b then x else y)
if-holds True p q = p refl
if-holds False p q = q refl

either-way : {A : Set} {P : A → Set} {x y : Run A} (b : Bool) → Holds P x → Holds P y → Holds P (if b then x else y)
either-way True p q = p
either-way False p q = q

record Sure (P : Prop) : Set where
  constructor sure
  field
    known : P

-- Points
point-at : {ρ : World Γ} {r : K.Interval} {k : Int Γ} → Point-is ρ r k → Meaning.point (given ρ) r ≡ k
point-at {ρ = ρ} p = p .stands-for id (given ρ) (given-agrees ρ)

module _ {ρ : World Γ} where
  zero-point : Point-is ρ K.zero start
  zero-point .mentioned = Mentions.zero-in _
  zero-point .stands-for σ at a = refl

  one-point : Point-is ρ K.one finish
  one-point .mentioned = Mentions.one-in _
  one-point .stands-for σ at a = refl

  meet-point : ∀ {r s k l} → Point-is ρ r k → Point-is ρ s l → Point-is ρ (K.meet r s) (k ∩ l)
  meet-point p q .mentioned = Mentions.meet-in _ (p .mentioned) (q .mentioned)
  meet-point {r} {s} p q .stands-for σ at a = trans (meet-right at r s) (cong₂ _∩_ (p .stands-for σ at a) (q .stands-for σ at a))

  join-point : ∀ {r s k l} → Point-is ρ r k → Point-is ρ s l → Point-is ρ (K.join r s) (k ∪ l)
  join-point p q .mentioned = Mentions.join-in _ (p .mentioned) (q .mentioned)
  join-point {r} {s} p q .stands-for σ at a = trans (join-right at r s) (cong₂ _∪_ (p .stands-for σ at a) (q .stands-for σ at a))

  opposite-point : ∀ {r k} → Point-is ρ r k → Point-is ρ (K.negate r) (opposite k)
  opposite-point p .mentioned = Mentions.negate-in _ (p .mentioned)
  opposite-point {r} p .stands-for σ at a = trans (negate-right at r) (cong opposite (p .stands-for σ at a))

  restricted : ∀ {f r k} → Face-is ρ f finish → Point-is ρ r k → Point-is ρ (K.restrict f r) k
  restricted {f} h p .mentioned = Mentions.restrict-in _ f (p .mentioned)
  restricted {f} {r} h p .stands-for σ at a = trans (restrict-right at f r (h .stands-for σ at a)) (p .stands-for σ at a)

  new-point : (l : Nat) → Point-is (ρ ▷I[ l ]) (K.dimension l) qI
  new-point l .mentioned = Mentions.dimension-in _ (placed-by (sym (newest-place ρ l)) placed)
  new-point l .stands-for σ at a = trans (dimension-right at l) (a l (newest-place ρ l))

-- Levels
pointwise-level : (at : Nat → Nat) (l : K.Level) {at' : Nat → Nat} → at ≡ at' → level at l ≡ level at' l
pointwise-level at l refl = refl

levelIn-right : (at : Nat → Nat) (env : Environment) {at' : Nat → Nat} → chosen at (Environment.levels env) ≡ at' →
  (l : K.Level) → level at (levelIn env l) ≡ level at' l
levelIn-right at env h l with Environment.levels env
... | [] = pointwise-level at l (trans (pointwise λ v → sym (Kernel.LevelCorrect.variable-right at v)) h)
... | k ∷ ks = trans (instantiated-right at _ l) (pointwise-level _ l h)

chosen-in : (at : Nat → Nat) (env : Environment) {at' : Nat → Nat} → chosen at (Environment.levels env) ≡ at' →
  (ks : List K.Level) (v : Nat) → (v < list-length ks) ≡ True → chosen at (levelsIn env ks) v ≡ chosen at' ks v
chosen-in at env {at'} h ks v = within ks v
  where
  within : {d d' : K.Level} (ks : List K.Level) (v : Nat) → (v < list-length ks) ≡ True →
    level at (fromMaybe d (list-index v (levelsIn env ks))) ≡ level at' (fromMaybe d' (list-index v ks))
  within (k ∷ ks) zero e = levelIn-right at env h k
  within (k ∷ ks) (suc v) e = within ks v e

levels-long : (env : Environment) (ks : List K.Level) → list-length (levelsIn env ks) ≡ list-length ks
levels-long env [] = refl
levels-long env (k ∷ ks) = cong suc (levels-long env ks)

module _ (means : Definitions) where
  known-at : ∀ {n k l} → l ≡ k → Known means n k → Known means n l
  known-at refl h = h

  -- The type that is kept for a name is the type of what it means.
  data Typed-by (n : String) (count : Nat) (a : Term) (at : Nat → Nat) : Set where
    typed-by : ∀ {i} {A : Ty ◇ i} {t : Tm ◇ A} → means .entry n at ≡ element A t → Term-is means count at [] a (type A) → Typed-by n count a at

  Defined-by : String → Nat → Term → (Nat → Nat) → Set
  Defined-by n count b at = Term-is means count at ([] {Entry ◇}) b (means .entry n at)

  -- What the kernel keeps for a name is right: its type is the type of what the name means, a definition stands for what its name means at
  -- every choice of its level variables, and so does its value. A definition that is computed on numerals directly is not covered.
  data Global-is (at : Nat → Nat) (n : String) : Global → Set where
    defined-is : ∀ {count a b v} → Sure (Known means n count) → (∀ at' → Typed-by n count a at') → (∀ at' → Defined-by n count b at') →
      Later-is means at (λ _ → nothing {◇}) v (means .entry n at) → Global-is at n (Defined Nothing count a b v)
    assumed-is : ∀ {count a} → Sure (Known means n count) → (∀ at' → Typed-by n count a at') → Global-is at n (Assumed count a)
    family-is : ∀ {d} → Global-is at n (Family d)

  module _ (at : Nat → Nat) where
    Gives : World Γ → Entry Γ → Value → Set
    Gives ρ x v = Value-is means at ρ v x

    -- A world fits what the kernel knows: the variables from the level on have no meaning yet, and the known face holds.
    record Fits-in (ctx : Context) (ρ : World Γ) : Set where
      constructor fits
      field
        outline : Outlined ρ
        unused : Sure (∀ k → ρ (k + Context.level ctx) ≡ nothing)
        holds : Sure (Face-is ρ (Context.faces ctx) finish)
        globals-are : ∀ n {g} → map-lookup n (Context.globals ctx) ≡ Just g → Global-is at n g
    open Fits-in public

    without-sides : ∀ {ctx} {ρ : World Γ} → Fits-in ctx ρ → Faceless Γ
    without-sides F = outlined-faceless (F .outline)

    later : {ρ : World Γ} {x : Entry Γ} {r : Run Value} → Holds (Gives ρ x) r → Later-is means at ρ r x
    later (yields v) = done-is v
    later refuses = refused-is
    later stops = stuck-is

    now : {ρ : World Γ} {x : Entry Γ} {r : Run Value} → Later-is means at ρ r x → Holds (Gives ρ x) r
    now (done-is v) = yields v
    now refused-is = refuses
    now stuck-is = stops

    holds-as : {ρ : World Γ} {x y : Entry Γ} {r : Run Value} → x ≡ y → Holds (Gives ρ x) r → Holds (Gives ρ y) r
    holds-as {ρ = ρ} {r = r} = taken (λ x → Holds (Gives ρ x) r)

    value-as : {ρ : World Γ} {x y : Entry Γ} {v : Value} → x ≡ y → Gives ρ x v → Gives ρ y v
    value-as {ρ = ρ} {v = v} = taken (λ x → Gives ρ x v)

    nth-right : ∀ {ρ : World Γ} {vs} {S : Entries Δ} {σ : Sub Γ Δ} {n x} → Values-are means at ρ vs (seen σ S) → At S n x → Holds (Gives ρ (moved σ x)) (nth n vs)
    nth-right (v ∷ vs) here = yields v
    nth-right (v ∷ vs) (there a) = nth-right vs a

    -- What is under a binder, filled with a value
    Filled : World Δ → (σ : Sub Δ Γ) → Value → Run Value → Body Γ → Set
    Filled {Δ = Δ} ρ σ v r (body A x) = (a : Tm Δ (A [ σ ]T)) → Gives ρ (element (A [ σ ]T) a) v → Holds (Gives ρ (moved (σ , a [ refl ]) x)) r

    filled-before : {ρ : World Θ} {v : Value} {r : Run Value} (σ : Sub Δ Γ) (δ : Sub Θ Δ) (w : Body Γ) →
      Filled ρ (σ ∘ δ) v r w → Filled ρ δ v r (moved-body σ w)
    filled-before {r = r} σ δ (body A x) h a va = holds-as {r = r} (sym (moved-twice (σ ↑) (δ , a [ refl ]) x)) (h a va)

    -- What the variables of an environment stand for after a substitution
    Acted : World Δ → Sub Δ Γ → Entry Γ → Value → Set
    Acted ρ σ x v = Gives ρ (moved σ x) v

    filled-none : {ρ : World Δ} {σ : Sub Δ Γ} {v : Value} (w : Body Γ) → Filled ρ σ v stuck w
    filled-none (body A x) a va = stops

    acted-levels : ∀ f ctx s env → Environment.levels (actEnvironment f ctx s env) ≡ Environment.levels env
    acted-levels f ctx [] env = refl
    acted-levels f ctx (x ∷ s) env = refl

    from-nothing : {ρ : World Γ} → Through (λ _ → nothing) [] ρ ε
    from-nothing .puts n ()
    from-nothing .places δ at a n ()
    from-nothing .elements n ()

    without-faces : ∀ {ctx} {ρ : World Γ} → Fits-in ctx ρ → Fits-in (record ctx { faces = [] }) ρ
    without-faces F .outline = F .outline
    without-faces F .unused = F .unused
    without-faces F .holds = sure (stands λ σ at a → refl)
    without-faces F .globals-are = F .globals-are

    unfolding-by : {ρ : World Γ} {x y : Entry Γ} {u : Unfolding} {g : Value → Run Value} → (∀ {v} → Gives ρ x v → Holds (Gives ρ y) (g v)) →
      Unfolding-is means at ρ u x → Unfolding-is means at ρ (unfoldingBy g u) y
    unfolding-by h rigid-is = rigid-is
    unfolding-by h (unfolds-is r) = unfolds-is (later (and-then (now r) h))

    later-number : ∀ k n → k + (n + 1) ≡ suc k + n
    later-number k n = trans (cong (k +_) (trans (+-next n 0) (cong suc (+-zero n)))) (+-next k n)

    -- A world with one more variable fits when that is the next one.
    inside : ∀ {ctx} {ρ : World Γ} (A : Ty Γ i) → Fits-in ctx ρ → Fits-in (extend ctx) (ρ ▷[ Context.level ctx ] A)
    insideI : ∀ {ctx} {ρ : World Γ} → Fits-in ctx ρ → Fits-in (extendDim ctx) (ρ ▷I[ Context.level ctx ])

    free : ∀ {ctx} {ρ : World Γ} → Fits-in ctx ρ → ρ (Context.level ctx) ≡ nothing
    free F = Sure.known (F .unused) 0

    not-new : ∀ k n → (n == (k + (n + 1))) ≡ False
    not-new k n = trans (cong (n ==_) (later-number k n)) (beyond k n)
      where
      beyond : ∀ k n → (n == (suc k + n)) ≡ False
      beyond k zero = refl
      beyond k (suc n) = trans (cong (λ m → suc n == suc m) (+-next k n)) (beyond k n)

    face-past : ∀ {f} {ρ : World Γ} {ρ' : World Δ} {σ : Sub Δ Γ} → Through ρ [] ρ' σ → Face-is ρ f finish → Face-is ρ' f finish
    face-past {σ = σ} h p .stands-for δ at a = p .stands-for (σ ∘ δ) at (h .places δ at a)

    inside {ctx = ctx} A F .outline = outlined-element (F .outline) (Context.level ctx) A
    inside {ctx = ctx} {ρ} A F .unused = sure λ k → trans (if-no (not-new k (Context.level ctx)))
      (cong (moved p) (trans (cong ρ (later-number k (Context.level ctx))) (Sure.known (F .unused) (suc k))))
    inside {ctx = ctx} {ρ} A F .holds = sure (face-past (past-element ρ (Context.level ctx) A (free F)) (Sure.known (F .holds)))
    inside A F .globals-are = F .globals-are
    insideI {ctx = ctx} F .outline = outlined-place (F .outline) (Context.level ctx)
    insideI {ctx = ctx} {ρ} F .unused = sure λ k → trans (if-no (not-new k (Context.level ctx)))
      (cong (moved pI) (trans (cong ρ (later-number k (Context.level ctx))) (Sure.known (F .unused) (suc k))))
    insideI {ctx = ctx} {ρ} F .holds = sure (face-past (past-place ρ (Context.level ctx) (free F)) (Sure.known (F .holds)))
    insideI F .globals-are = F .globals-are

    -- A program in the context with one more place gives a line.
    line-by : ∀ {ctx} {ρ : World Γ} {y : Entry (Γ ▷I)} (g : Context → K.Interval → Run Value) → Holds (Gives (ρ ▷I[ Context.level ctx ]) y) (g (extendDim ctx) (freshDim ctx)) → Line-is means at ρ (lineBy ctx g) y
    line-by {y = y} g h = abstracted-is (lazy-is (later h)) (through-same _) (sym (moved-id y))

    moved-body-id : (w : Body Γ) → moved-body id w ≡ w
    moved-body-id (body A x) = cong (body A) (moved-id x)

    not-both : ∀ {u} {P : Set} → With-paths u → With-transport u → P
    not-both with-paths ()

    carried-function-right : ∀ {ρ : World Γ} {n o l a b r u} {h i j k} {C : Ty (Γ ▷I) h} {A : Ty (Γ ▷I) i} {B : Ty (Γ ▷I ▷ A) j} {s : k ≡ larger i j} {m : Int Γ} {t : Tm Γ (C [ ⟨ start ⟩I ]T)} → Seen-as C (Π A B s) → With-transport (means .uses) →
      Value-is means at (ρ ▷I[ l ]) a (type A) → Closure-is means at (ρ ▷I[ l ]) b (body A (type B)) → (c : Unchanging C m) → Point-is ρ r m →
      Gives ρ (element (C [ ⟨ start ⟩I ]T) t) u → Gives ρ (carried-to C m c t) (VLam n (transportFunction o l a b r u))
    carried-function-right {A = A} {B} {s} {m} {t} same allowed a b c p u = lam-is {s = s}
      (carried-is {A = A} {B} {s} {m} {c} {t} allowed a b p u (through-same _) (trans (sym (carried-body-is A B s m c t)) (sym (moved-body-id (carried-body A B s m c t))))) (carried-function A B s m c t)

    opaque
      unfolding carried-body

      filled-carried : ∀ {i j k} {A : Ty (Γ ▷I) i} {B : Ty (Γ ▷I ▷ A) j} {s : k ≡ larger i j} {m : Int Γ} {c : Unchanging (Π A B s) m} {t : Tm Γ (Π A B s [ ⟨ start ⟩I ]T)} {ρ : World Δ} {v r} (σ : Sub Δ Γ) →
        ((x : Tm Δ (A [ ⟨ finish ⟩I ∘ σ ]T)) → Gives ρ (element (A [ ⟨ finish ⟩I ∘ σ ]T) x) v →
          Holds (Gives ρ (applied-at (A [ σ ↑I ]T) (B [ σ ↑I ↑ ]T) s (m [ σ ]I) (unchanging-at {A = Π A B s} {m} c σ) (t [ σ ] refl) x)) r) → Filled ρ σ v r (carried-body A B s m c t)
      filled-carried σ h = h

    -- A path at one of its ends is what it was given there.
    at-ends : ∀ {ctx} {ρ : World Γ} {i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)} {k a b r m} → Fits-in ctx ρ →
      Gives ρ (element (A [ ⟨ start ⟩I ]T) s) a → Gives ρ (element (A [ ⟨ finish ⟩I ]T) e) b → Point-is ρ r k →
      (Point-is ρ (K.restrict (Context.faces ctx) r) k → Holds (Gives ρ (element (A [ ⟨ k ⟩I ]T) (point w refl k refl))) m) →
      Holds (Gives ρ (element (A [ ⟨ k ⟩I ]T) (point w refl k refl)))
        (if K.isZero (K.restrict (Context.faces ctx) r) then done a else (if K.isOne (K.restrict (Context.faces ctx) r) then done b else m))
    at-ends {ctx = ctx} {ρ} {A = A} {w = w} {k} {r = r} F a b p h = if-holds (K.isZero r') (λ z → yields (value-as (cong at-place (trans (sym (isZero-right (given ρ) r' z)) (point-at met))) a)) λ _ →
      if-holds (K.isOne r') (λ o → yields (value-as (cong at-place (trans (sym (isOne-right (given ρ) r' o)) (point-at met))) b)) λ _ → h met
      where
      r' = K.restrict (Context.faces ctx) r
      met : Point-is ρ r' k
      met = restricted (Sure.known (F .holds)) p
      at-place : Int _ → Entry _
      at-place k = element (A [ ⟨ k ⟩I ]T) (point w refl k refl)

    evaluated : ∀ f {ctx} {ρ : World Γ} {env count at'} {S : Entries Δ} {σ : Sub Γ Δ} {t x} → Fits-in ctx ρ → Values-are means at ρ (Environment.values env) (seen σ S) →
      chosen at (Environment.levels env) ≡ at' → Term-is means count at' S t x → Holds (Gives ρ (moved σ x)) (eval f ctx env t)
    delayed-right : ∀ f {ctx} {ρ : World Γ} {env count at'} {S : Entries Δ} {σ : Sub Γ Δ} {t x} → Fits-in ctx ρ → Values-are means at ρ (Environment.values env) (seen σ S) →
      chosen at (Environment.levels env) ≡ at' → Term-is means count at' S t x → Holds (Gives ρ (moved σ x)) (delayed f ctx env t)
    evalDim-right : ∀ f {ctx} {ρ : World Γ} {env count at'} {S : Entries Δ} {σ : Sub Γ Δ} {t k} → Fits-in ctx ρ → Values-are means at ρ (Environment.values env) (seen σ S) →
      chosen at (Environment.levels env) ≡ at' → Term-is means count at' S t (place k) → Holds (λ r → Sure (Point-is ρ r (k [ σ ]I))) (evalDim f ctx env t)
    intervalOf-right : ∀ f {ctx} {ρ : World Γ} {v k} → Fits-in ctx ρ → Gives ρ (place k) v → Holds (λ r → Sure (Point-is ρ r k)) (intervalOf f ctx v)
    instantiate-right : ∀ f {ctx} {ρ : World Γ} {b w v} → Closure-is means at ρ b w → Fits-in ctx ρ → Filled ρ id v (instantiate f b ctx v) w
    at-right : ∀ f {ctx} {ρ : World Γ} {b x r k} → Line-is means at ρ b x → Fits-in ctx ρ → Point-is ρ r k → Holds (Gives ρ (moved ⟨ k ⟩I x)) (E.at f b ctx r)
    constant-right : ∀ f {ctx} {ρ : World Γ} {n ks x} → Fits-in ctx ρ → Known means n (list-length ks) → x ≡ moved ε (means .entry n (chosen at ks)) → Holds (Gives ρ x) (constant f ctx n ks)
    act-right : ∀ f {ctx} {ρ : World Γ} {s} {ρ' : World Δ} {σ : Sub Δ Γ} {x v} → Fits-in ctx ρ' → Through ρ s ρ' σ → Gives ρ x v → Acted ρ' σ x (act f ctx s v)
    acted-right : ∀ f {ctx} {ρ : World Γ} {s} {ρ' : World Δ} {σ : Sub Δ Γ} {x v} → Fits-in ctx ρ' → Through ρ s ρ' σ → Gives ρ x v → Holds (Acted ρ' σ x) (acted f ctx s v)
    act-values : ∀ f {ctx} {ρ : World Γ} {s} {ρ' : World Δ} {σ : Sub Δ Γ} {vs S} → Fits-in ctx ρ' → Through ρ s ρ' σ → Values-are means at ρ vs S →
      Values-are means at ρ' (list-map (act f ctx s) vs) (seen σ S)
    act-environment : ∀ f {ctx} {ρ : World Γ} {s} {ρ' : World Δ} {σ : Sub Δ Γ} {env S} → Fits-in ctx ρ' → Through ρ s ρ' σ → Values-are means at ρ (Environment.values env) S →
      Values-are means at ρ' (Environment.values (actEnvironment f ctx s env)) (seen σ S)
    rebuilt-right : ∀ f {ctx} {ρ : World Γ} {s} {ρ' : World Δ} {σ : Sub Δ Γ} {x n} → Fits-in ctx ρ' → Through ρ s ρ' σ → Neutral-is means at ρ n x → Holds (Acted ρ' σ x) (rebuilt f ctx s n)
    exposed-right : ∀ f {ctx} {ρ : World Γ} {x v} → Fits-in ctx ρ → Gives ρ x v → Holds (Gives ρ x) (exposed f ctx v)
    settled-right : ∀ f {ctx} {ρ : World Γ} {x v} → Fits-in ctx ρ → Gives ρ x v → Holds (Gives ρ x) (E.settled f ctx v)
    unfolded-right : ∀ f {ctx} {ρ : World Γ} {x v u} → Fits-in ctx ρ → Gives ρ x v → Unfolding-is means at ρ u x → Holds (Gives ρ x) (unfolded f ctx v u)
    whnf-right : ∀ f {ctx} {ρ : World Γ} {x v} → Fits-in ctx ρ → Gives ρ x v → Holds (Gives ρ x) (whnf f ctx v)
    apply-right : ∀ f {ctx} {ρ : World Γ} {i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {a : Tm Γ A} {o g u} → Fits-in ctx ρ → Gives ρ (element (Π A B s) t) g → Gives ρ (element A a) u →
      Holds (Gives ρ (element (B [ ⟨ a ⟩ ]T) (app {B = B} {s} t refl a refl))) (apply f ctx o g u)
    applying-right : ∀ f {ctx} {ρ : World Γ} {i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {a : Tm Γ A} {o g u} → Fits-in ctx ρ → Unfolding-is means at ρ g (element (Π A B s) t) → Gives ρ (element A a) u →
      Unfolding-is means at ρ (applying f ctx o u g) (element (B [ ⟨ a ⟩ ]T) (app {B = B} {s} t refl a refl))
    first-right : ∀ f {ctx} {ρ : World Γ} {i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {v} → Fits-in ctx ρ → Gives ρ (element (Σ A B s) t) v → Holds (Gives ρ (element A (part₁ {B = B} {s} t refl refl))) (E.first f ctx v)
    second-right : ∀ f {ctx} {ρ : World Γ} {i j k} {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {v} → Fits-in ctx ρ → Gives ρ (element (Σ A B s) t) v →
      Holds (Gives ρ (element (B [ ⟨ part₁ {B = B} {s} t refl refl ⟩ ]T) (part₂ {B = B} {s} t refl refl))) (E.second f ctx v)
    pathApply-right : ∀ f {ctx} {ρ : World Γ} {i} {A : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {w : Tm Γ (Path A s e)} {k v a b r} → Fits-in ctx ρ →
      Gives ρ (element (Path A s e) w) v → Gives ρ (element (A [ ⟨ start ⟩I ]T) s) a → Gives ρ (element (A [ ⟨ finish ⟩I ]T) e) b → Point-is ρ r k →
      Holds (Gives ρ (element (A [ ⟨ k ⟩I ]T) (point w refl k refl))) (pathApply f ctx v a b r)
    at-new : ∀ f {ctx} {ρ : World Γ} {b x} → Fits-in ctx ρ → Line-is means at ρ b x → Holds (Gives (ρ ▷I[ Context.level ctx ]) x) (E.at f b (extendDim ctx) (freshDim ctx))
    applyClo-right : ∀ f {ctx} {ρ : World Γ} {s} {ρ' : World Δ} {σ : Sub Δ Γ} {b w v} → Closure-is means at ρ b w → Through ρ s ρ' σ → Fits-in ctx ρ' → Filled ρ' σ v (applyClo f b s ctx v) w
    transport-right : ∀ f {ctx} {ρ : World Γ} {x a r u} {i} {A : Ty (Γ ▷I) i} {m : Int Γ} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} → With-transport (means .uses) → Fits-in ctx ρ →
      Line-is means at ρ a (type A) → (c : Unchanging A m) → Point-is ρ r m → Gives ρ (element (A [ ⟨ start ⟩I ]T) t) u → Holds (Gives ρ (carried-to A m c t)) (transport f ctx x a r u)
    transportPair-right : ∀ f {ctx} {ρ : World Γ} {a b r u} {h i j k} {C : Ty (Γ ▷I) h} {A : Ty (Γ ▷I) i} {B : Ty (Γ ▷I ▷ A) j} {s : k ≡ larger i j} {m : Int Γ} {t : Tm Γ (C [ ⟨ start ⟩I ]T)} → Seen-as C (Σ A B s) → With-transport (means .uses) → Fits-in ctx ρ →
      Value-is means at (ρ ▷I[ Context.level ctx ]) a (type A) → Closure-is means at (ρ ▷I[ Context.level ctx ]) b (body A (type B)) → (c : Unchanging C m) → Point-is ρ r m →
      Gives ρ (element (C [ ⟨ start ⟩I ]T) t) u → Gives ρ (carried-to C m c t) (transportPair f ctx a b r u)
    applyLine-right : ∀ f {ctx} {ρ : World Γ} {s} {ρ' : World Δ} {σ : Sub Δ Γ} {b x r k} → Line-is means at ρ b x → Through ρ s ρ' σ → Fits-in ctx ρ' → Point-is ρ' r k →
      Holds (Gives ρ' (moved (σ ,I k) x)) (applyLine f b s ctx r)

    evaluated none F vs l t = stops
    evaluated (more f) F vs l (var-is a) = nth-right vs a
    evaluated (more f) {env = env} {σ = σ} F vs l (const-is {n} {ks} known _ e) = constant-right f F (known-at (levels-long env ks) known)
      (trans (moved-on σ (means .entry n _) e) (cong (moved ε) (known .fixed λ v h → sym (chosen-in at env l ks v h))))
    evaluated (more f) {env = env} {σ = σ} F vs l (univ-is {k} _ e) = yields (univ-is (trans (cong (moved σ) e) (cong (λ i → type (U i)) (sym (levelIn-right at env l k)))))
    evaluated (more f) {σ = σ} F vs l (pi-is {A = A} {s = s} a b e) = and-then (delayed-right f F vs l a) λ va → yields (pi-is {s = s} va (closure-is vs l b refl) (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (lam-is {s = s} b e) = yields (lam-is {s = s} (closure-is vs l b refl) (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (app-is {f = g} {u} {s = s} t a e) = and-then (evaluated f F vs l t) λ vt →
      and-then (delayed-right f F vs l a) λ wa → holds-as (sym (cong (moved σ) e)) (apply-right f {s = s} F vt wa)
    evaluated (more f) {σ = σ} F vs l (sigma-is {s = s} a b e) = and-then (delayed-right f F vs l a) λ va → yields (sigma-is {s = s} va (closure-is vs l b refl) (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (tuple-is {a} {b} {s = s} t u e) = and-then (delayed-right f F vs l t) λ vt →
      and-then (delayed-right f F vs l u) λ wu → yields (tuple-is {s = s} vt wu (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (fst-is {u} {s = s} t e) = and-then (evaluated f F vs l t) λ vt → holds-as (sym (cong (moved σ) e)) (first-right f {s = s} F vt)
    evaluated (more f) {σ = σ} F vs l (snd-is {u} {s = s} t e) = and-then (evaluated f F vs l t) λ vt → holds-as (sym (cong (moved σ) e)) (second-right f {s = s} F vt)
    evaluated (more f) {σ = σ} F vs l (path-is {u = u} {v} allowed a s t e) = and-then (delayed-right f F vs l s) λ ws →
      and-then (delayed-right f F vs l t) λ zt → yields (path-is allowed (line-is vs l a refl) ws zt (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (along-is b e) = yields (along-is (line-is vs l b refl) (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (point-is {t} {u} {v} {r} w s t' k e) = and-then (evaluated f F vs l w) λ h₁ →
      and-then (delayed-right f F vs l s) λ h₂ → and-then (delayed-right f F vs l t') λ h₃ →
      and-then (evalDim-right f F vs l k) λ h₄ → holds-as (sym (cong (moved σ) e)) (pathApply-right f F h₁ h₂ h₃ (Sure.known h₄))
    evaluated (more f) {σ = σ} F vs l (transp-is {A = A} {m} {c} allowed a k t e) = and-then (evalDim-right f F vs l k) λ vk →
      and-then (delayed-right f F vs l t) λ vt → holds-as (sym (cong (moved σ) e))
        (transport-right f allowed F (line-is vs l a refl) (unchanging-at {A = A} {m} c σ) (Sure.known vk) vt)
    evaluated (more f) {σ = σ} F vs l (start-is e) = yields (dim-is zero-point (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (finish-is e) = yields (dim-is one-point (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (meet-is {r} {s} p q e) = and-then (evalDim-right f F vs l p) λ vp →
      and-then (evalDim-right f F vs l q) λ wq → yields (dim-is (meet-point (Sure.known vp) (Sure.known wq)) (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (join-is {r} {s} p q e) = and-then (evalDim-right f F vs l p) λ vp →
      and-then (evalDim-right f F vs l q) λ wq → yields (dim-is (join-point (Sure.known vp) (Sure.known wq)) (cong (moved σ) e))
    evaluated (more f) {σ = σ} F vs l (opposite-is {r} p e) = and-then (evalDim-right f F vs l p) λ vp → yields (dim-is (opposite-point (Sure.known vp)) (cong (moved σ) e))
    evaluated (more f) F vs l (let-is {u = u} a t b) = and-then (delayed-right f F vs l t) λ vt → evaluated f F (vt ∷ vs) l b

    delayed-right none F vs l t = stops
    delayed-right (more f) F vs l (var-is a) = nth-right vs a
    delayed-right (more f) {env = env} {σ = σ} F vs l (univ-is {k} _ e) = yields (univ-is (trans (cong (moved σ) e) (cong (λ i → type (U i)) (sym (levelIn-right at env l k)))))
    delayed-right (more f) {σ = σ} F vs l (lam-is {s = s} b e) = yields (lam-is {s = s} (closure-is vs l b refl) (cong (moved σ) e))
    delayed-right (more f) {σ = σ} F vs l (along-is b e) = yields (along-is (line-is vs l b refl) (cong (moved σ) e))
    delayed-right (more f) F vs l t@(const-is _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(pi-is _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(app-is _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(sigma-is _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(tuple-is _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(fst-is _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(snd-is _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(path-is _ _ _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(point-is _ _ _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(transp-is _ _ _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(start-is _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(finish-is _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(meet-is _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(join-is _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(opposite-is _ _) = yields (lazy-is (later (evaluated f F vs l t)))
    delayed-right (more f) F vs l t@(let-is _ _ _) = yields (lazy-is (later (evaluated f F vs l t)))

    evalDim-right none F vs l t = stops
    evalDim-right (more f) F vs l t = and-then (evaluated f F vs l t) (intervalOf-right f F)

    intervalOf-right none F v = stops
    intervalOf-right (more f) {ρ = ρ} F (dim-is p e) = yields (sure (restricted (Sure.known (F .holds)) (stands (p .mentioned) λ σ at a → trans (p .stands-for σ at a) (cong (_[ σ ]I) (sym (same-place e))))))
    intervalOf-right (more f) F (lazy-is r) = and-then (now r) (intervalOf-right f F)
    intervalOf-right (more f) F (univ-is _) = stops
    intervalOf-right (more f) F (pi-is _ _ _) = stops
    intervalOf-right (more f) F (lam-is _ _) = stops
    intervalOf-right (more f) F (sigma-is _ _ _) = stops
    intervalOf-right (more f) F (tuple-is _ _ _) = stops
    intervalOf-right (more f) F (path-is _ _ _ _ _) = stops
    intervalOf-right (more f) F (along-is _ _) = stops
    intervalOf-right (more f) F (neutral-is _ _ _) = stops

    constant-right none F known e = stops
    constant-right (more f) {ctx} {ρ} {n} {ks} {x} F known e with map-lookup n (Context.globals ctx) | F .globals-are n
    ... | Nothing | g = stops
    ... | Just (Family d) | g = stops
    ... | Just (Assumed c a) | g = yields (neutral-is (const-is known e) rigid-is unit)
    ... | Just (Defined faster c a b v) | g with g refl
    ...   | defined-is _ _ d h = yields (neutral-is (const-is known e) (unfolds-is (value ks e)) unit)
      where
      value : (ks : List K.Level) → x ≡ moved ε (means .entry n (chosen at ks)) →
        Later-is means at ρ (if list-null ks then v else eval f (record ctx { faces = [] }) (record { values = [] ; levels = ks }) b) x
      value [] e = taken (Later-is means at ρ v) (trans (cong (λ at → moved ε (means .entry n at)) (pointwise λ m → sym (Kernel.LevelCorrect.variable-right at m))) (sym e))
        (later-moves means at from-nothing h)
      value (k ∷ ks) e = later (holds-as (sym e) (evaluated f (without-faces F) [] refl (d (chosen at (k ∷ ks)))))

    act-right f {s = []} F h v = value-moves means at h v
    act-right f {s = y ∷ s} {σ = σ} F h (univ-is e) = univ-is (cong (moved σ) e)
    act-right f {s = y ∷ s} {σ = σ} F h (dim-is p e) = dim-is (through-point p h) (cong (moved σ) e)
    act-right f {s = y ∷ s} {σ = σ} F h (neutral-is (var-is e e') rigid-is c) = neutral-is (var-is (h .elements _ e) (cong (moved σ) e')) rigid-is unit
    act-right f {s = y ∷ s} F h (neutral-is (var-is e e') (unfolds-is r) ())
    act-right f {s = y ∷ s} F h v@(pi-is _ _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(lam-is _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(sigma-is _ _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(tuple-is _ _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(path-is _ _ _ _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(along-is _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(lazy-is _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(neutral-is (const-is _ _) _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(neutral-is (app-is _ _ _) _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(neutral-is (fst-is _ _) _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(neutral-is (snd-is _ _) _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(neutral-is (point-is _ _ _ _ _) _ _) = lazy-is (later (acted-right f F h v))
    act-right f {s = y ∷ s} F h v@(neutral-is (transp-is _ _ _ _ _) _ _) = lazy-is (later (acted-right f F h v))

    acted-right none F h v = stops
    acted-right (more f) {σ = σ} F h (univ-is e) = yields (univ-is (cong (moved σ) e))
    acted-right (more f) {σ = σ} F h (dim-is p e) = yields (dim-is (through-point p h) (cong (moved σ) e))
    acted-right (more f) F h (lazy-is r) = and-then (now r) (acted-right f F h)
    acted-right (more f) {σ = σ} F h (pi-is {s = s} a b e) = yields (pi-is {s = s} (act-right f F h a) (afterward-is b h refl) (cong (moved σ) e))
    acted-right (more f) {σ = σ} F h (lam-is {s = s} b e) = yields (lam-is {s = s} (afterward-is b h refl) (cong (moved σ) e))
    acted-right (more f) {σ = σ} F h (sigma-is {s = s} a b e) = yields (sigma-is {s = s} (act-right f F h a) (afterward-is b h refl) (cong (moved σ) e))
    acted-right (more f) {σ = σ} F h (tuple-is {s = s} a b e) = yields (tuple-is {s = s} (act-right f F h a) (act-right f F h b) (cong (moved σ) e))
    acted-right (more f) {σ = σ} F h (path-is allowed a u v e) = yields (path-is allowed (afterward-is a h refl) (act-right f F h u) (act-right f F h v) (cong (moved σ) e))
    acted-right (more f) {σ = σ} F h (along-is b e) = yields (along-is (afterward-is b h refl) (cong (moved σ) e))
    acted-right (more f) F h (neutral-is n u c) = rebuilt-right f F h n

    act-values f F h [] = []
    act-values f F h (v ∷ vs) = act-right f F h v ∷ act-values f F h vs

    act-environment f {s = []} F h vs = values-move means at h vs
    act-environment f {s = y ∷ s} F h vs = act-values f F h vs

    rebuilt-right none F h n = stops
    rebuilt-right (more f) {σ = σ} F h (var-is e e') = yields (neutral-is (var-is (h .elements _ e) (cong (moved σ) e')) rigid-is unit)
    rebuilt-right (more f) {σ = σ} F h (const-is known e) = constant-right f F known (moved-on σ _ e)
    rebuilt-right (more f) {σ = σ} F h (app-is {s = s} n u e) = and-then (rebuilt-right f F h n) λ v → holds-as (sym (cong (moved σ) e)) (apply-right f {s = s} F v (act-right f F h u))
    rebuilt-right (more f) {σ = σ} F h (fst-is {s = s} n e) = and-then (rebuilt-right f F h n) λ v → holds-as (sym (cong (moved σ) e)) (first-right f {s = s} F v)
    rebuilt-right (more f) {σ = σ} F h (snd-is {s = s} n e) = and-then (rebuilt-right f F h n) λ v → holds-as (sym (cong (moved σ) e)) (second-right f {s = s} F v)
    rebuilt-right (more f) {σ = σ} F h (point-is n u w p e) = and-then (rebuilt-right f F h n) λ v →
      holds-as (sym (cong (moved σ) e)) (pathApply-right f F v (act-right f F h u) (act-right f F h w) (through-point p h))
    rebuilt-right (more f) {σ = σ} F h (transp-is {A = A} {m} {c} allowed a p u e) = holds-as (sym (cong (moved σ) e))
      (transport-right f allowed F (afterward-is a h refl) (unchanging-at {A = A} {m} c σ) (through-point p h) (act-right f F h u))

    exposed-right none F v = stops
    exposed-right (more f) F (lazy-is r) = and-then (now r) (exposed-right f F)
    exposed-right (more f) {ctx} F v@(neutral-is {n} {x = x} n' u c) = either-way (stale ctx n)
      (and-then (holds-as (moved-id x) (rebuilt-right f F (through-same _) n')) (settled-right f F)) (unfolded-right f F v u)
    exposed-right (more f) F v@(univ-is _) = yields v
    exposed-right (more f) F v@(pi-is _ _ _) = yields v
    exposed-right (more f) F v@(lam-is _ _) = yields v
    exposed-right (more f) F v@(sigma-is _ _ _) = yields v
    exposed-right (more f) F v@(tuple-is _ _ _) = yields v
    exposed-right (more f) F v@(path-is _ _ _ _ _) = yields v
    exposed-right (more f) F v@(along-is _ _) = yields v
    exposed-right (more f) F v@(dim-is _ _) = yields v

    settled-right none F v = stops
    settled-right (more f) {ctx} F v@(neutral-is {n} n' u c) = either-way (solvedHead ctx n) (exposed-right f F v) (unfolded-right f F v u)
    settled-right (more f) F v@(univ-is _) = exposed-right f F v
    settled-right (more f) F v@(pi-is _ _ _) = exposed-right f F v
    settled-right (more f) F v@(lam-is _ _) = exposed-right f F v
    settled-right (more f) F v@(sigma-is _ _ _) = exposed-right f F v
    settled-right (more f) F v@(tuple-is _ _ _) = exposed-right f F v
    settled-right (more f) F v@(path-is _ _ _ _ _) = exposed-right f F v
    settled-right (more f) F v@(along-is _ _) = exposed-right f F v
    settled-right (more f) F v@(dim-is _ _) = exposed-right f F v
    settled-right (more f) F v@(lazy-is _) = exposed-right f F v

    unfolded-right none F v u = stops
    unfolded-right (more f) F v rigid-is = yields v
    unfolded-right (more f) {ctx} F v (unfolds-is {h} r) = either-way (Context.visible ctx h) (and-then (now r) (exposed-right f F)) (yields v)

    whnf-right none F v = stops
    whnf-right (more f) F v = and-then (exposed-right f F v) λ where
      v@(univ-is _) → yields v
      v@(pi-is _ _ _) → yields v
      v@(lam-is _ _) → yields v
      v@(sigma-is _ _ _) → yields v
      v@(tuple-is _ _ _) → yields v
      v@(path-is _ _ _ _ _) → yields v
      v@(along-is _ _) → yields v
      v@(dim-is _ _) → yields v
      v@(neutral-is _ _ _) → yields v
      v@(lazy-is _) → yields v

    apply-right none F g a = stops
    apply-right (more f) {s = s} {a = a} F (lam-is {s = s'} b e) u = instantiate-right f (taken (Closure-is means at _ _) (function-parts (without-sides F) {s = s} {s' = s'} e) b) F a u
    apply-right (more f) {s = s} F (neutral-is n g c) u = yields (neutral-is (app-is {s = s} n u refl) (applying-right f {s = s} F g u) unit)
    apply-right (more f) {s = s} {a = a} F (lazy-is r) u = and-then (exposed-right f F (lazy-is r)) λ where
      (lam-is {s = s'} b e) → instantiate-right f (taken (Closure-is means at _ _) (function-parts (without-sides F) {s = s} {s' = s'} e) b) F a u
      (neutral-is n g c) → yields (neutral-is (app-is {s = s} n u refl) (applying-right f {s = s} F g u) unit)
      (univ-is _) → stops
      (pi-is _ _ _) → stops
      (sigma-is _ _ _) → stops
      (tuple-is _ _ _) → stops
      (path-is _ _ _ _ _) → stops
      (along-is _ _) → stops
      (dim-is _ _) → stops
      (lazy-is _) → stops
    apply-right (more none) F (univ-is _) u = stops
    apply-right (more (more f)) F (univ-is _) u = stops
    apply-right (more none) F (pi-is _ _ _) u = stops
    apply-right (more (more f)) F (pi-is _ _ _) u = stops
    apply-right (more none) F (sigma-is _ _ _) u = stops
    apply-right (more (more f)) F (sigma-is _ _ _) u = stops
    apply-right (more none) F (tuple-is _ _ _) u = stops
    apply-right (more (more f)) F (tuple-is _ _ _) u = stops
    apply-right (more none) F (path-is _ _ _ _ _) u = stops
    apply-right (more (more f)) F (path-is _ _ _ _ _) u = stops
    apply-right (more none) F (along-is _ _) u = stops
    apply-right (more (more f)) F (along-is _ _) u = stops
    apply-right (more none) F (dim-is _ _) u = stops
    apply-right (more (more f)) F (dim-is _ _) u = stops

    applying-right f {s = s} F rigid-is u = rigid-is
    applying-right f {s = s} F (unfolds-is r) u = unfolding-by (λ v → apply-right f {s = s} F v u) (unfolds-is r)

    first-right none F v = stops
    first-right (more f) {s = s} F (tuple-is {s = s'} a b e) = yields (value-as (first-part (without-sides F) {s = s} {s' = s'} e) a)
    first-right (more f) {s = s} F (neutral-is n g c) = yields (neutral-is (fst-is {s = s} n refl) (unfolding-by (first-right f {s = s} F) g) unit)
    first-right (more f) {s = s} F (lazy-is r) = and-then (exposed-right f F (lazy-is r)) λ where
      (tuple-is {s = s'} a b e) → yields (value-as (first-part (without-sides F) {s = s} {s' = s'} e) a)
      (neutral-is n g c) → yields (neutral-is (fst-is {s = s} n refl) (unfolding-by (first-right f {s = s} F) g) unit)
      (univ-is _) → stops
      (pi-is _ _ _) → stops
      (lam-is _ _) → stops
      (sigma-is _ _ _) → stops
      (path-is _ _ _ _ _) → stops
      (along-is _ _) → stops
      (dim-is _ _) → stops
      (lazy-is _) → stops
    first-right (more none) F (univ-is _) = stops
    first-right (more (more f)) F (univ-is _) = stops
    first-right (more none) F (pi-is _ _ _) = stops
    first-right (more (more f)) F (pi-is _ _ _) = stops
    first-right (more none) F (lam-is _ _) = stops
    first-right (more (more f)) F (lam-is _ _) = stops
    first-right (more none) F (sigma-is _ _ _) = stops
    first-right (more (more f)) F (sigma-is _ _ _) = stops
    first-right (more none) F (path-is _ _ _ _ _) = stops
    first-right (more (more f)) F (path-is _ _ _ _ _) = stops
    first-right (more none) F (along-is _ _) = stops
    first-right (more (more f)) F (along-is _ _) = stops
    first-right (more none) F (dim-is _ _) = stops
    first-right (more (more f)) F (dim-is _ _) = stops

    second-right none F v = stops
    second-right (more f) {s = s} F (tuple-is {s = s'} a b e) = yields (value-as (second-part (without-sides F) {s = s} {s' = s'} e) b)
    second-right (more f) {s = s} F (neutral-is n g c) = yields (neutral-is (snd-is {s = s} n refl) (unfolding-by (second-right f {s = s} F) g) unit)
    second-right (more f) {s = s} F (lazy-is r) = and-then (exposed-right f F (lazy-is r)) λ where
      (tuple-is {s = s'} a b e) → yields (value-as (second-part (without-sides F) {s = s} {s' = s'} e) b)
      (neutral-is n g c) → yields (neutral-is (snd-is {s = s} n refl) (unfolding-by (second-right f {s = s} F) g) unit)
      (univ-is _) → stops
      (pi-is _ _ _) → stops
      (lam-is _ _) → stops
      (sigma-is _ _ _) → stops
      (path-is _ _ _ _ _) → stops
      (along-is _ _) → stops
      (dim-is _ _) → stops
      (lazy-is _) → stops
    second-right (more none) F (univ-is _) = stops
    second-right (more (more f)) F (univ-is _) = stops
    second-right (more none) F (pi-is _ _ _) = stops
    second-right (more (more f)) F (pi-is _ _ _) = stops
    second-right (more none) F (lam-is _ _) = stops
    second-right (more (more f)) F (lam-is _ _) = stops
    second-right (more none) F (sigma-is _ _ _) = stops
    second-right (more (more f)) F (sigma-is _ _ _) = stops
    second-right (more none) F (path-is _ _ _ _ _) = stops
    second-right (more (more f)) F (path-is _ _ _ _ _) = stops
    second-right (more none) F (along-is _ _) = stops
    second-right (more (more f)) F (along-is _ _) = stops
    second-right (more none) F (dim-is _ _) = stops
    second-right (more (more f)) F (dim-is _ _) = stops

    pathApply-right none F v a b k = stops
    pathApply-right (more f) {A = A} {w = w} F (along-is l e) a b k = at-ends {A = A} {w = w} F a b k λ k' → at-right f (taken (Line-is means at _ _) (path-parts (without-sides F) e) l) F k'
    pathApply-right (more f) {A = A} {w = w} F (neutral-is n g c) a b k = at-ends {A = A} {w = w} F a b k λ k' →
      yields (neutral-is (point-is n a b k' refl) (unfolding-by (λ v → pathApply-right f F v a b k') g) unit)
    pathApply-right (more f) {A = A} {w = w} F (lazy-is r) a b k = at-ends {A = A} {w = w} F a b k λ k' → and-then (exposed-right f F (lazy-is r)) λ where
      (along-is l e) → at-right f (taken (Line-is means at _ _) (path-parts (without-sides F) e) l) F k'
      (neutral-is n g c) → yields (neutral-is (point-is n a b k' refl) (unfolding-by (λ v → pathApply-right f F v a b k') g) unit)
      (univ-is _) → stops
      (pi-is _ _ _) → stops
      (lam-is _ _) → stops
      (sigma-is _ _ _) → stops
      (tuple-is _ _ _) → stops
      (path-is _ _ _ _ _) → stops
      (dim-is _ _) → stops
      (lazy-is _) → stops
    pathApply-right (more none) {A = A} {w = w} F (univ-is _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more (more f)) {A = A} {w = w} F (univ-is _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more none) {A = A} {w = w} F (pi-is _ _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more (more f)) {A = A} {w = w} F (pi-is _ _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more none) {A = A} {w = w} F (lam-is _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more (more f)) {A = A} {w = w} F (lam-is _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more none) {A = A} {w = w} F (sigma-is _ _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more (more f)) {A = A} {w = w} F (sigma-is _ _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more none) {A = A} {w = w} F (tuple-is _ _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more (more f)) {A = A} {w = w} F (tuple-is _ _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more none) {A = A} {w = w} F (path-is _ _ _ _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more (more f)) {A = A} {w = w} F (path-is _ _ _ _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more none) {A = A} {w = w} F (dim-is _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops
    pathApply-right (more (more f)) {A = A} {w = w} F (dim-is _ _) a b k = at-ends {A = A} {w = w} F a b k λ _ → stops

    instantiate-right none {w = w} b F = filled-none w
    instantiate-right (more f) b F = applyClo-right f b (through-same _) F

    at-right none b F k = stops
    at-right (more f) b F k = applyLine-right f b (through-same _) F k

    -- A line at a new variable is the line itself.
    at-new f {ctx} {ρ} {x = x} F b = holds-as (trans (moved-twice (pI ↑I) ⟨ qI ⟩I x) (moved-id x))
      (at-right f (line-moves means at (past-place ρ (Context.level ctx) (free F)) b) (insideI F) (new-point (Context.level ctx)))

    applyClo-right none {w = w} b h F = filled-none w
    applyClo-right (more f) {ctx} {s = s} {ρ'} {δ} {v = v} (closure-is {env} {S = S} {σ} {A = A} {x} vs l t e) h F =
      taken (Filled ρ' δ v _) (sym e) (filled-before σ δ (body A x) λ a va →
        evaluated f F (va ∷ taken (Values-are means at ρ' _) (trans (seen-twice σ δ S) (sym (seen-twice p (σ ∘ δ , a [ refl ]) S))) (act-environment f F h vs))
          (trans (cong (chosen at) (acted-levels f ctx s env)) l) t)
    applyClo-right (more f) {ρ' = ρ'} {δ} {v = v} (afterward-is {σ = σ} {w'} b k e) h F =
      taken (Filled ρ' δ v _) (sym e) (filled-before σ δ w' (applyClo-right f b (through-then k h) F))
    applyClo-right (more f) {ρ' = ρ'} {δ} {v = v} (applied-is {s = s} w e) h F = taken (Filled ρ' δ v _) (sym e) λ a va → apply-right f {s = s} F (act-right f F h w) va
    applyClo-right (more f) {ρ' = ρ'} {δ} {v = v} (applied-too-is {s = s} w e) h F = taken (Filled ρ' δ v _) (sym e) λ a va → apply-right f {s = s} F (act-right f F h w) va

    applyClo-right (more f) {ctx} {s = su} {ρ'} {δ} {v = v} (carried-is {l = l} {av} {bv} {q} {σ = σ} {A} {B} {s} {m} {c} {t} allowed a b p w j e) h F =
      taken (Filled ρ' δ v _) (sym e) (filled-before σ δ (carried-body A B s m c t) (filled-carried {A = A} {B} {s} {m} {c} {t} (σ ∘ δ) result))
      where
      τ = σ ∘ δ
      H = through-then j h
      A* = A [ τ ↑I ]T
      B* = B [ τ ↑I ↑ ]T
      m* = m [ τ ]I
      c* : Unchanging (Π A* B* s) m*
      c* = unchanging-at {A = Π A B s} {m} c τ
      t* = t [ τ ] refl
      r* : Point-is ρ' (K.substitute su q) m*
      r* = through-point p H
      d : Unchanging-parts (parts A* B*) m*
      d = functions-stay-in (F .outline) r* A* B* s c*
      cA : Unchanging A* m*
      cA = first-unchanging A* B* m* d
      next-one = Context.level ctx
      past₁ = past-place ρ' next-one (free F)
      result : (x : Tm _ (A* [ ⟨ finish ⟩I ]T)) → Gives ρ' (element (A* [ ⟨ finish ⟩I ]T) x) v → Holds (Gives ρ' (applied-at A* B* s m* c* t* x)) _
      result x vx = and-then (at-right f back-line F zero-point) λ v₂ → and-then (apply-right f {s = s} F (act-right f F h (value-moves means at j w)) v₂) λ v₃ →
        holds-as (sym (carried-applied A* B* s m* c* d t* x)) (transport-right f allowed F result-line (Functions.result-unchanging A* B* m* d x) r* v₃)
        where
        y = carried-back A* m* cA x
        argument : Context → K.Interval → Run Value
        argument d k = transport f d "i" (lineBy d (λ e t → done (act f e ((l , K.join k (K.negate t)) ∷ su) av))) (K.join (K.substitute su q) k) v
        target : Context → K.Interval → Run Value
        target d k = E.at f (lineBy ctx argument) d k >>= λ v₁ → applyClo f bv ((l , k) ∷ su) d v₁
        back-line : Line-is means at ρ' (lineBy ctx argument) (element A* y)
        back-line = line-by {ctx = ctx} argument (holds-as (back-as-carried A* m* cA x) (transport-right f allowed (insideI F)
          (line-by {ctx = extendDim ctx} (λ e t → done (act f e ((l , K.join (freshDim ctx) (K.negate t)) ∷ su) av)) (yields (act-right f (insideI (insideI F)) (put-place l (past (past H past₁) (past-place _ _ (free (insideI F)))) (join-point (through-point (new-point next-one) (past-place _ _ (free (insideI F)))) (opposite-point (new-point (Context.level (extendDim ctx)))))) a)))
          (back-unchanging (A* [ pI ↑I ]T) (m* [ pI ]I) qI (unchanging-at {A = A*} {m*} cA pI)) (join-point (through-point r* past₁) (new-point next-one)) (value-moves means at past₁ vx)))
        result-at : (y : Tm _ A*) → ∀ {v₁} → Gives (ρ' ▷I[ next-one ]) (element A* y) v₁ → Holds (Gives (ρ' ▷I[ next-one ]) (type (B* [ ⟨ y ⟩ ]T))) (applyClo f bv ((l , freshDim ctx) ∷ su) (extendDim ctx) v₁)
        result-at y v₁ = applyClo-right f b (put-place l (past H past₁) (new-point next-one)) (insideI F) y v₁
        result-line : Line-is means at ρ' (lineBy ctx target) (type (B* [ ⟨ y ⟩ ]T))
        result-line = line-by {ctx = ctx} target (and-then (at-new f F back-line) (result-at y))

    transport-right none allowed F a c p u = stops
    transport-right (more f) {ctx} {ρ} {r = r} {A = A} {m} {t} allowed F a c p u = if-holds (K.isOne r') (λ o → yields (value-as (carried-nowhere A m c t (trans (sym (point-at met)) (isOne-right (given ρ) r' o))) u)) λ _ →
      and-then (at-right f (line-moves means at (past-place ρ (Context.level ctx) (free F)) a) (insideI F) (new-point (Context.level ctx))) λ v →
      and-then (whnf-right f (insideI F) v) λ where
        (univ-is e) → yields (value-as (carried-seen-in-universe (seen-as e) m c t) u)
        (pi-is {s = s} a' b e) → yields (carried-function-right (seen-as e) allowed a' b c met u)
        (sigma-is {s = s} a' b e) → yields (transportPair-right f {s = s} (seen-as e) allowed F a' b c met u)
        (path-is allowed' _ _ _ _) → not-both allowed' allowed
        (neutral-is _ _ _) → yields (neutral-is (transp-is {c = c} allowed a met u refl) rigid-is unit)
        (lam-is _ _) → stops
        (tuple-is _ _ _) → stops
        (along-is _ _) → stops
        (dim-is _ _) → stops
        (lazy-is _) → stops
      where
      r' = K.restrict (Context.faces ctx) r
      met : Point-is ρ r' m
      met = restricted (Sure.known (F .holds)) p

    transportPair-right f {ctx} {ρ} {a = av} {bv} {rv} {uv} {A = A} {B} {s} {m} {t} same allowed F a b c p u = tuple-is {s = s} (lazy-is (later (at-right f forth-line F one-point)))
      (lazy-is (later (and-then (second-right f {s = s} F u) λ v → transport-right f allowed F second-line (Pairs.second-unchanging A B m d front) p v)))
      (carried-pair A B s m c d t)
      where
      next-one = Context.level ctx
      past₁ = past-place ρ next-one (free F)
      d : Unchanging-parts (parts A B) m
      d = pairs-stay-in (F .outline) p A B s c
      cA : Unchanging A m
      cA = first-unchanging A B m d
      front : Tm _ (A [ ⟨ start ⟩I ]T)
      front = Pairs.Carry.front A B s m t
      y = carried-forth A m cA front
      forth : Context → K.Interval → Run Value
      forth d k = first f d uv >>= λ v → transport f d "i" (lineBy d (λ e t → done (act f e ((next-one , K.meet k t) ∷ []) av))) (K.join rv (K.negate k)) v
      second : Context → K.Interval → Run Value
      second d k = E.at f (lineBy ctx forth) d k >>= λ v → applyClo f bv ((next-one , k) ∷ []) d v
      forth-line : Line-is means at ρ (lineBy ctx forth) (element A y)
      forth-line = line-by {ctx = ctx} forth (and-then (first-right f {s = s} (insideI F) (value-moves means at past₁ u)) λ v → holds-as (forth-as-carried A m cA front) (transport-right f allowed (insideI F)
        (line-by {ctx = extendDim ctx} (λ e t → done (act f e ((next-one , K.meet (freshDim ctx) t) ∷ []) av)) (yields (act-right f (insideI (insideI F)) (put-place next-one (past past₁ (past-place _ _ (free (insideI F))))
          (meet-point (through-point (new-point next-one) (past-place _ _ (free (insideI F)))) (new-point (Context.level (extendDim ctx))))) a)))
        (forth-unchanging (A [ pI ↑I ]T) (m [ pI ]I) qI (unchanging-at {A = A} {m} cA pI)) (join-point (through-point p past₁) (opposite-point (new-point next-one))) v))
      second-at : (y : Tm _ A) → ∀ {v} → Gives (ρ ▷I[ next-one ]) (element A y) v → Holds (Gives (ρ ▷I[ next-one ]) (type (B [ ⟨ y ⟩ ]T))) (applyClo f bv ((next-one , freshDim ctx) ∷ []) (extendDim ctx) v)
      second-at y v = applyClo-right f b (put-place next-one past₁ (new-point next-one)) (insideI F) y v
      second-line : Line-is means at ρ (lineBy ctx second) (type (B [ ⟨ y ⟩ ]T))
      second-line = line-by {ctx = ctx} second (and-then (at-new f F forth-line) (second-at y))

    applyLine-right none b h F k = stops
    applyLine-right (more f) {ctx} {s = s} {ρ'} {δ} {k = k} (line-is {env} {S = S} {σ} {y} vs l t e) h F p =
      holds-as (sym (trans (cong (moved (δ ,I k)) e) (moved-twice (σ ↑I) (δ ,I k) y)))
        (evaluated f F (dim-is p refl ∷ taken (Values-are means at ρ' _) (trans (seen-twice σ δ S) (sym (seen-twice pI ((σ ∘ δ) ,I k) S))) (act-environment f F h vs))
          (trans (cong (chosen at) (acted-levels f ctx s env)) l) t)
    applyLine-right (more f) {σ = δ} {k = k} (afterward-is {σ = σ} {y} b j e) h F p =
      holds-as (sym (trans (cong (moved (δ ,I k)) e) (moved-twice (σ ↑I) (δ ,I k) y))) (applyLine-right f b (through-then j h) F p)
    applyLine-right (more f) {σ = δ} {k = k} (abstracted-is {l} {σ = σ} {y} v j e) h F p =
      yields (value-as (sym (trans (cong (moved (δ ,I k)) e) (moved-twice (σ ↑I) (δ ,I k) y))) (act-right f F (put-place l (through-then j h) p) v))
