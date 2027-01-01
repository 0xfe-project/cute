module Kernel.AdmitCorrect where

open import Equality
open import Fragment.Contexts
open import Fragment.Places
open import Fragment.Universes
open import Kernel.Heff hiding (Int; each; accepted)
open import Kernel.LevelCorrect using (level)
open import Kernel.Worlds
open import Kernel.Meanings
open import Kernel.Parts
open import Kernel.EvalCorrect
open import Kernel.ConversionCorrect using (implied)
open import Kernel.CheckCorrect
open import Kernel.Growth
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Value
open import Kernel.Eval hiding (second; Found)
open import Kernel.Check hiding (Entry)

-- What the kernel keeps is right at every choice of numbers for the level variables, and a name that it does not know means nothing.
record Right-globals (means : Definitions) (globals : OrdMap String Global) : Set where
  field
    globals-right : ∀ at n {g} → map-lookup n globals ≡ Just g → Global-is means at n g
    others-nothing : ∀ n → map-lookup n globals ≡ Nothing → ∀ at → Sure (means .entry n at ≡ nothing)
open Right-globals

-- Before any definition, no name means anything.
none-right : Right-globals (record { entry = λ _ _ → nothing }) map-empty
none-right .globals-right at n ()
none-right .others-nothing n e at = sure refl

-- All parts of a type, or of a term of that type, are covered, at every choice of numbers for the level variables.
Within-type : Definitions → Nat → Term → Set
Within-type means count a = ∀ at → Beyond means count at ([] {Entry ◇}) a → Nowhere

Within : Definitions → Nat → Term → Term → Set
Within means count a b = ∀ at {i} {A : Ty ◇ i} → Term-is means count at [] a (type A) → Beyond-as means count at [] b A → Nowhere

-- After a definition was accepted, its name has a meaning. The term stands for it, and its type is what the type of the definition stands for.
-- All other names mean what they meant, and what the kernel keeps is still right.
data Extended (means : Definitions) (n : String) (count : Nat) (a b : Term) (ctx : Context) : Set where
  extended : (means' : Definitions) → (∀ m → (n == m) ≡ False → ∀ at → Sure (means' .entry m at ≡ means .entry m at)) →
    (∀ at → Typed-by means' n count a at) → (∀ at → Defined-by means' n count b at) → Right-globals means' (Context.globals ctx) → Extended means n count a b ctx

-- The term a stands for a type, and the term b stands for an element of it. Names have the meaning that they had before the definition.
data Typed (means : Definitions) (count : Nat) (a b : Term) (at : Nat → Nat) : Set where
  typed : ∀ {i} {A : Ty ◇ i} {t : Tm ◇ A} → Term-is means count at [] a (type A) → Term-is means count at [] b (element A t) → Typed means count a b at

private
  nowhere : {A : Set} → Nowhere → A
  nowhere ()

  always : {A : Set} {P : (Nat → Nat) → A → Set} (m : Run A) → (∀ at → Holds (P at) m) → Holds (λ x → ∀ at → P at x) m
  always (done x) h = yields λ at → by (h at)
    where
    by : ∀ {P} → Holds P (done x) → P x
    by (yields p) = p
  always refused h = refuses
  always stuck h = stops

-- What checking a definition gives at one choice of numbers
data Accepted (means : Definitions) (count : Nat) (a b : Term) (at : Nat → Nat) : Set where
  type-beyond : Beyond means count at ([] {Entry ◇}) a → Accepted means count a b at
  term-beyond : ∀ {i} {A : Ty ◇ i} → Term-is means count at [] a (type A) → Beyond-as means count at [] b A → Accepted means count a b at
  accepted : ∀ {i} {A : Ty ◇ i} {t : Tm ◇ A} → Term-is means count at [] a (type A) → Term-is means count at [] b (element A t) → Accepted means count a b at

module _ {means : Definitions} where
  empty-fits : ∀ {ctx at} → Context.faces ctx ≡ [] → Right-globals means (Context.globals ctx) → Fits-in means at ctx (λ _ → nothing {◇})
  empty-fits e G .unused = sure λ k → refl
  empty-fits {ctx} e G .holds = sure (known-face e)
    where
    known-face : ∀ {f} → f ≡ [] → Face-is (λ _ → nothing {◇}) f finish
    known-face refl = stands λ σ at a → refl
  empty-fits {at = at} e G .globals-are n h = G .globals-right at n h

  top-scope : ∀ {ctx at count} → Context.faces ctx ≡ [] → Context.universes ctx ≡ count → Right-globals means (Context.globals ctx) →
    Scope-is means count at (topScope ctx) (λ _ → nothing {◇}) []
  top-scope {ctx} {at} e u G = record
    { in-context = empty-fits {ctx} {at} e G
    ; values-are = []
    ; levels-are = sure (pointwise λ v → Kernel.LevelCorrect.variable-right at v)
    ; universes-are = sure u
    ; entries-are = [] }

  module _ (fuel : Fuel) (ctx : Context) (n : String) (count : Nat) (a b : Term) (no-faces : Context.faces ctx ≡ []) (G : Right-globals means (Context.globals ctx)) where
    private
      inner = record ctx { universes = count }
      kept = withGlobal ctx n (Defined Nothing count a b (eval fuel ctx empty b))

    checked-definition : ∀ at → Holds (λ ctx' → Accepted means count a b at × Sure (ctx' ≡ kept)) (admit-admitted fuel ctx (Definition n count a b))
    checked-definition at = and-then (universeOf-right means count at fuel a S) λ where
        (beyond h) → and-then (anyway means count at {P = λ _ → Unit} (eval fuel inner empty a >>= λ v → check fuel (topScope inner) b v) unit) λ _ → yields (type-beyond h , sure refl)
        (a-type {A} h) → and-then (and-then (evaluate-right means count at fuel S h) λ v → check-right means count at fuel {A = A} b S v) λ where
          (beyond k) → yields (term-beyond {A = A} h k , sure refl)
          (checked k) → yields (accepted {A = A} h k , sure refl)
      where
      S = top-scope {inner} {at} {count} no-faces refl G

    module _ (new : map-lookup n (Context.globals ctx) ≡ Nothing) (A-within : Within-type means count a) (B-within : Within means count a b)
      (all : ∀ at → Accepted means count a b at) where
      -- The meaning is taken where the level variables that are out of scope are zero, so that it does not depend on them.
      within-count : (Nat → Nat) → Nat → Nat
      within-count at v = if v < count then at v else 0

      within-agrees : ∀ at v → (v < count) ≡ True → within-count at v ≡ at v
      within-agrees at v e = Kernel.LevelCorrect.if-yes e

      within-same : ∀ {at at'} → (∀ v → (v < count) ≡ True → at v ≡ at' v) → within-count at ≡ within-count at'
      within-same {at} {at'} h = pointwise λ v → by v (v < count) refl
        where
        by : ∀ v r → (v < count) ≡ r → (if r then at v else 0) ≡ (if r then at' v else 0)
        by v True e = h v e
        by v False e = refl

      meaning-of : ∀ {at} → Accepted means count a b at → Entry ◇
      meaning-of (type-beyond _) = nothing
      meaning-of (term-beyond _ _) = nothing
      meaning-of (accepted {A = A} {t} _ _) = element A t

      meaning : (Nat → Nat) → Entry ◇
      meaning at = meaning-of (all (within-count at))

      means' : Definitions
      means' .entry m at = if n == m then meaning at else means .entry m at

      itself : ∀ at → means' .entry n at ≡ meaning at
      itself at = Kernel.LevelCorrect.if-yes (text-same n)

      other : ∀ m → (n == m) ≡ False → ∀ at → means' .entry m at ≡ means .entry m at
      other m e at = Kernel.LevelCorrect.if-no e

      known-other : ∀ {m k} → Known means m k → ∀ at → means .entry m at ≡ means' .entry m at
      known-other {m} known at = by (n == m) refl
        where
        never : ∀ {x : Entry ◇} {P : Prop} → x ≡ nothing → Is-element x → P
        never refl ()
        by : ∀ r → (n == m) ≡ r → means .entry m at ≡ (if r then meaning at else means .entry m at)
        by False e = refl
        by True e = never (trans (cong (λ m → means .entry m at) (sym (same n m e))) (Sure.known (G .others-nothing n new at))) (known .an-element at)

      term-kept : ∀ at {t x} → Term-is means count (within-count at) ([] {Entry ◇}) t x → Term-is means' count at [] t x
      term-kept at h = term-grows known-other (levels-change count (within-agrees at) means h)

      type-kept : ∀ at → Typed-by means' n count a at
      type-kept at = by (all (within-count at)) refl
        where
        by : ∀ r → all (within-count at) ≡ r → Typed-by means' n count a at
        by (type-beyond h) e = nowhere (A-within _ h)
        by (term-beyond {A = A} h k) e = nowhere (B-within _ {A = A} h k)
        by (accepted {A = A} h k) e = typed-by {A = A} (trans (itself at) (cong meaning-of e)) (term-kept at h)

      defined : ∀ at → Defined-by means' n count b at
      defined at = taken (Term-is means' count at [] b) (sym (itself at)) (by (all (within-count at)))
        where
        by : ∀ r → Term-is means' count at [] b (meaning-of {within-count at} r)
        by (type-beyond h) = nowhere (A-within _ h)
        by (term-beyond {A = A} h k) = nowhere (B-within _ {A = A} h k)
        by (accepted h k) = term-kept at k

      known-itself : Known means' n count
      known-itself .an-element at = has-element (type-kept at)
        where
        has-element : ∀ {a at} → Typed-by means' n count a at → Is-element (means' .entry n at)
        has-element (typed-by e _) = by e
          where
          by : ∀ {i x} {A : Ty ◇ i} {t : Tm ◇ A} → x ≡ element A t → Is-element x
          by refl = is-element
      known-itself .fixed {at} {at'} h = trans (itself at) (trans (cong (λ at → meaning-of (all at)) (within-same h)) (sym (itself at')))

      kept-global : ∀ at m {g} → Sure (means' .entry m at ≡ means .entry m at) → (∀ at → Sure (means' .entry m at ≡ means .entry m at)) → Global-is means at m g → Global-is means' at m g
      kept-global at m e all-e (defined-is known ty d v) = defined-is (sure (still-known known-other (Sure.known known))) (λ at' → typed-on (all-e at') (ty at'))
          (λ at' → taken (Term-is means' _ at' [] _) (sym (Sure.known (all-e at'))) (term-grows known-other (d at')))
          (taken (Later-is means' at (λ _ → nothing) _) (sym (Sure.known e)) (later-grows known-other v))
        where
        typed-on : ∀ {k a at'} → Sure (means' .entry m at' ≡ means .entry m at') → Typed-by means m k a at' → Typed-by means' m k a at'
        typed-on e (typed-by d h) = typed-by (trans (Sure.known e) d) (term-grows known-other h)
      kept-global at m e all-e (assumed-is known ty) = assumed-is (sure (still-known known-other (Sure.known known))) (λ at' → typed-on (all-e at') (ty at'))
        where
        typed-on : ∀ {k a at'} → Sure (means' .entry m at' ≡ means .entry m at') → Typed-by means m k a at' → Typed-by means' m k a at'
        typed-on e (typed-by d h) = typed-by (trans (Sure.known e) d) (term-grows known-other h)
      kept-global at m e all-e family-is = family-is

      -- The value that is kept stands for the meaning, with the fuel that there was.
      value-right : ∀ at → Later-is means' at (λ _ → nothing {◇}) (eval fuel ctx empty b) (means' .entry n at)
      value-right at = later-grows known-other (taken (Later-is means at (λ _ → nothing) _) (sym (itself at)) (by (all (within-count at))))
        where
        by : ∀ r → Later-is means at (λ _ → nothing) (eval fuel ctx empty b) (meaning-of {within-count at} r)
        by (type-beyond h) = nowhere (A-within _ h)
        by (term-beyond {A = A} h k) = nowhere (B-within _ {A = A} h k)
        by (accepted {A = A} {t} h k) = later means at (holds-as means at refl
          (evaluated means at fuel {σ = id} (empty-fits {ctx} {at} no-faces G) [] (pointwise λ v → Kernel.LevelCorrect.variable-right at v) (levels-change count (within-agrees at) means k)))

      globals-after : Right-globals means' (map-insert n (Defined Nothing count a b (eval fuel ctx empty b)) (Context.globals ctx))
      globals-after .globals-right at m = by (n == m) refl
        where
        by : ∀ r → (n == m) ≡ r → ∀ {g} → (if r then Just (Defined Nothing count a b (eval fuel ctx empty b)) else map-lookup m (Context.globals ctx)) ≡ Just g → Global-is means' at m g
        by False e h = kept-global at m (sure (other m e at)) (λ at → sure (other m e at)) (G .globals-right at m h)
        by True e h = taken (λ m → Global-is means' at m _) (same n m e) (added h)
          where
          Right : Maybe Global → Set
          Right Nothing = Unit
          Right (Just g) = Global-is means' at n g
          added : ∀ {g} → Just (Defined Nothing count a b (eval fuel ctx empty b)) ≡ Just g → Global-is means' at n g
          added h = taken Right h (defined-is (sure known-itself) type-kept defined (value-right at))
      globals-after .others-nothing m h at = by (n == m) refl h
        where
        by : ∀ r → (n == m) ≡ r → (if r then Just (Defined Nothing count a b (eval fuel ctx empty b)) else map-lookup m (Context.globals ctx)) ≡ Nothing → Sure (means' .entry m at ≡ nothing)
        by False e h = sure (trans (other m e at) (Sure.known (G .others-nothing m h at)))

    -- The kernel refuses a name that is already taken.
    new-name : ∀ r → map-lookup n (Context.globals ctx) ≡ r → Holds (λ _ → Sure (map-lookup n (Context.globals ctx) ≡ Nothing))
      (require (not (maybe False (λ _ → True) r) || False))
    new-name Nothing e = yields (sure e)
    new-name (Just _) e = refuses

    -- If the kernel admits a definition, all of whose parts are covered, its name gets a meaning that has the type of the definition.
    admit-right : Within-type means count a → Within means count a b → Holds (Extended means n count a b) (admit fuel ctx (Definition n count a b))
    admit-right A-within B-within = and-then (new-name (map-lookup n (Context.globals ctx)) refl) λ new → implied
      (λ h → taken (Extended means n count a b) (sym (Sure.known (h (λ _ → 0) .snd)))
        (extended (means' (Sure.known new) A-within B-within (λ at → h at .fst)) (λ m e at → sure (other (Sure.known new) A-within B-within (λ at → h at .fst) m e at))
          (type-kept (Sure.known new) A-within B-within (λ at → h at .fst)) (defined (Sure.known new) A-within B-within (λ at → h at .fst))
          (globals-after (Sure.known new) A-within B-within (λ at → h at .fst))))
      (always (admit-admitted fuel ctx (Definition n count a b)) checked-definition)

    -- If the kernel admits a definition, all of whose parts are covered, its term has its type.
    typed-right : Within-type means count a → Within means count a b → Holds (λ _ → ∀ at → Typed means count a b at) (admit fuel ctx (Definition n count a b))
    typed-right A-within B-within = and-then (new-name (map-lookup n (Context.globals ctx)) refl) λ _ → implied (λ h at → by (h at .fst))
      (always (admit-admitted fuel ctx (Definition n count a b)) checked-definition)
      where
      by : ∀ {at} → Accepted means count a b at → Typed means count a b at
      by (type-beyond h) = nowhere (A-within _ h)
      by (term-beyond {A = A} h k) = nowhere (B-within _ {A = A} h k)
      by (accepted {A = A} {t} h k) = typed {A = A} {t} h k
