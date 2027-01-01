module Terms.Levels where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Bool
open import Equality using (_≡_; refl; cong; sym; trans)
open import Syntax.Contexts using (Nat; zero; suc)

-- A level in cute is the largest of a number and of some level variables, each with a number added. This file follows the operations on
-- levels in cute's kernel. A definition with level variables stands for what it becomes at every choice of numbers for them, and there
-- the operations mean what they should.

record Added : Set where
  constructor _plus_
  field
    variable-number : Nat
    more : Nat

data Offsets : Set where
  [] : Offsets
  _∷_ : Added → Offsets → Offsets

infixr 5 _∷_

record Level : Set where
  constructor level
  field
    least : Nat
    offsets : Offsets

max : Nat → Nat → Nat
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

at-least : Nat → Nat → Bool
at-least m zero = true
at-least zero (suc n) = false
at-least (suc m) (suc n) = at-least m n

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

either : Bool → Bool → Bool
either true b = true
either false b = b

some-at-least : Offsets → Nat → Bool
some-at-least [] least = false
some-at-least ((v plus k) ∷ vs) least = either (at-least k least) (some-at-least vs least)

normal : Nat → Offsets → Level
normal least vs = level (if some-at-least vs least then zero else least) vs

fixed : Nat → Level
fixed n = level n []

level-variable : Nat → Level
level-variable v = level zero ((v plus zero) ∷ [])

further : Nat → Offsets → Offsets
further by [] = []
further by ((v plus k) ∷ vs) = (v plus (by + k)) ∷ further by vs

raised : Nat → Level → Level
raised by (level least vs) = normal (by + least) (further by vs)

data Order : Set where
  before same after : Order

order : Nat → Nat → Order
order zero zero = same
order zero (suc w) = before
order (suc v) zero = after
order (suc v) (suc w) = order v w

merged : Offsets → Offsets → Offsets
merge-from : Added → Offsets → Offsets → Offsets
merge-by : Order → Added → Offsets → Added → Offsets → Offsets → Offsets

merged [] ws = ws
merged (x ∷ vs) ws = merge-from x vs ws

merge-from x vs [] = x ∷ vs
merge-from (v plus j) vs ((w plus k) ∷ ws) = merge-by (order v w) (v plus j) vs (w plus k) ws (merge-from (v plus j) vs ws)

merge-by same (v plus j) vs (w plus k) ws rest = (v plus max j k) ∷ merged vs ws
merge-by before x vs y ws rest = x ∷ merged vs (y ∷ ws)
merge-by after x vs y ws rest = y ∷ rest

highest : Level → Level → Level
highest (level m vs) (level n ws) = normal (max m n) (merged vs ws)

instantiated-from : (Nat → Level) → Level → Offsets → Level
instantiated-from f l [] = l
instantiated-from f l ((v plus k) ∷ vs) = instantiated-from f (highest l (raised k (f v))) vs

instantiated : (Nat → Level) → Level → Level
instantiated f (level least vs) = instantiated-from f (fixed least) vs

-- What a level is when the variables are numbers
largest : (Nat → Nat) → Offsets → Nat
largest ρ [] = zero
largest ρ ((v plus k) ∷ vs) = max (k + ρ v) (largest ρ vs)

meaning : (Nat → Nat) → Level → Nat
meaning ρ (level least vs) = max least (largest ρ vs)

max-zero : ∀ m → max m zero ≡ m
max-zero zero = refl
max-zero (suc m) = refl

max-assoc : ∀ k m n → max (max k m) n ≡ max k (max m n)
max-assoc zero m n = refl
max-assoc (suc k) zero n = refl
max-assoc (suc k) (suc m) zero = refl
max-assoc (suc k) (suc m) (suc n) = cong suc (max-assoc k m n)

max-swap : ∀ m n → max m n ≡ max n m
max-swap zero n = sym (max-zero n)
max-swap (suc m) zero = refl
max-swap (suc m) (suc n) = cong suc (max-swap m n)

max-same : ∀ m → max m m ≡ m
max-same zero = refl
max-same (suc m) = cong suc (max-same m)

max-plus : ∀ k m n → k + max m n ≡ max (k + m) (k + n)
max-plus zero m n = refl
max-plus (suc k) m n = cong suc (max-plus k m n)

plus-max : ∀ j k m → max j k + m ≡ max (j + m) (k + m)
plus-max zero k m = sym (absorbed k m)
  where
  absorbed : ∀ k m → max m (k + m) ≡ k + m
  absorbed zero m = max-same m
  absorbed (suc k) zero = refl
  absorbed (suc k) (suc m) = cong suc (trans (cong (max m) (slide k m)) (trans (absorbed (suc k) m) (sym (slide k m))))
    where
    slide : ∀ k m → k + suc m ≡ suc (k + m)
    slide zero m = refl
    slide (suc k) m = cong suc (slide k m)
plus-max (suc j) zero m = trans (sym (largest-first (suc j) m)) (max-swap m (suc j + m))
  where
  largest-first : ∀ j m → max m (j + m) ≡ j + m
  largest-first j m = sym (plus-max zero j m)
plus-max (suc j) (suc k) m = cong suc (plus-max j k m)

max-exchange : ∀ a b c d → max (max a b) (max c d) ≡ max (max a c) (max b d)
max-exchange a b c d = trans (max-assoc a b (max c d)) (trans (cong (max a) (trans (sym (max-assoc b c d)) (trans (cong (λ x → max x d) (max-swap b c)) (max-assoc c b d)))) (sym (max-assoc a c (max b d))))

-- A number that is at most one of those that are added to variables does not change the largest.
small-least : ∀ ρ vs least → some-at-least vs least ≡ true → max least (largest ρ vs) ≡ largest ρ vs
small-least ρ ((v plus k) ∷ vs) least h = by-case (at-least k least) refl h
  where
  absorbed : ∀ k least m → at-least k least ≡ true → max least (k + m) ≡ k + m
  absorbed k zero m h = refl
  absorbed (suc k) (suc least) m h = cong suc (absorbed k least m h)
  by-case : ∀ b → at-least k least ≡ b → either b (some-at-least vs least) ≡ true → max least (max (k + ρ v) (largest ρ vs)) ≡ max (k + ρ v) (largest ρ vs)
  by-case true e h = trans (sym (max-assoc least (k + ρ v) _)) (cong (λ x → max x (largest ρ vs)) (absorbed k least (ρ v) e))
  by-case false e h = trans (trans (sym (max-assoc least (k + ρ v) _)) (cong (λ x → max x (largest ρ vs)) (max-swap least (k + ρ v))))
    (trans (max-assoc (k + ρ v) least _) (cong (max (k + ρ v)) (small-least ρ vs least h)))

normal-means : ∀ ρ least vs → meaning ρ (normal least vs) ≡ max least (largest ρ vs)
normal-means ρ least vs = by-case (some-at-least vs least) refl
  where
  by-case : ∀ b → some-at-least vs least ≡ b → max (if b then zero else least) (largest ρ vs) ≡ max least (largest ρ vs)
  by-case true e = sym (small-least ρ vs least e)
  by-case false e = refl

fixed-means : ∀ ρ n → meaning ρ (fixed n) ≡ n
fixed-means ρ n = max-zero n

variable-means : ∀ ρ v → meaning ρ (level-variable v) ≡ ρ v
variable-means ρ v = max-zero (ρ v)

further-means : ∀ ρ by least vs → max (by + least) (largest ρ (further by vs)) ≡ by + max least (largest ρ vs)
further-means ρ by least [] = trans (max-zero _) (cong (by +_) (sym (max-zero least)))
further-means ρ by least ((v plus k) ∷ vs) = trans (trans (sym (max-assoc (by + least) ((by + k) + ρ v) _))
    (cong (λ x → max x (largest ρ (further by vs))) (trans (cong (max (by + least)) (assoc by k (ρ v))) (sym (max-plus by least (k + ρ v))))))
  (trans (further-means ρ by (max least (k + ρ v)) vs) (cong (by +_) (max-assoc least (k + ρ v) _)))
  where
  assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  assoc zero b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

raised-means : ∀ ρ by l → meaning ρ (raised by l) ≡ by + meaning ρ l
raised-means ρ by (level least vs) = trans (normal-means ρ (by + least) (further by vs)) (further-means ρ by least vs)

same-order : ∀ v w → order v w ≡ same → v ≡ w
same-order zero zero h = refl
same-order (suc v) (suc w) h = cong suc (same-order v w h)

merged-means : ∀ ρ vs ws → largest ρ (merged vs ws) ≡ max (largest ρ vs) (largest ρ ws)
merge-from-means : ∀ ρ x vs ws → largest ρ (merge-from x vs ws) ≡ max (largest ρ (x ∷ vs)) (largest ρ ws)
merge-by-means : ∀ ρ v j vs w k ws o → order v w ≡ o → largest ρ (merge-by o (v plus j) vs (w plus k) ws (merge-from (v plus j) vs ws)) ≡
  max (largest ρ ((v plus j) ∷ vs)) (largest ρ ((w plus k) ∷ ws))

merged-means ρ [] ws = refl
merged-means ρ (x ∷ vs) ws = merge-from-means ρ x vs ws

merge-from-means ρ x vs [] = sym (max-zero _)
merge-from-means ρ (v plus j) vs ((w plus k) ∷ ws) = merge-by-means ρ v j vs w k ws (order v w) refl

merge-by-means ρ v j vs w k ws same e = trans (cong (max (max j k + ρ v)) (merged-means ρ vs ws))
  (trans (cong (λ x → max x (max (largest ρ vs) (largest ρ ws))) (trans (plus-max j k (ρ v)) (cong (λ w → max (j + ρ v) (k + ρ w)) (same-order v w e))))
    (max-exchange (j + ρ v) (k + ρ w) (largest ρ vs) (largest ρ ws)))
merge-by-means ρ v j vs w k ws before e = trans (cong (max (j + ρ v)) (merged-means ρ vs ((w plus k) ∷ ws))) (sym (max-assoc (j + ρ v) (largest ρ vs) _))
merge-by-means ρ v j vs w k ws after e = trans (cong (max (k + ρ w)) (merge-from-means ρ (v plus j) vs ws))
  (trans (sym (max-assoc (k + ρ w) a b)) (trans (cong (λ x → max x b) (max-swap (k + ρ w) a)) (max-assoc a (k + ρ w) b)))
  where
  a = largest ρ ((v plus j) ∷ vs)
  b = largest ρ ws

highest-means : ∀ ρ l k → meaning ρ (highest l k) ≡ max (meaning ρ l) (meaning ρ k)
highest-means ρ (level m vs) (level n ws) = trans (normal-means ρ (max m n) (merged vs ws))
  (trans (cong (max (max m n)) (merged-means ρ vs ws)) (max-exchange m n (largest ρ vs) (largest ρ ws)))

-- cute accepts a small level below a large one if the highest of the two is the large one.
fits-means : ∀ ρ small large → highest small large ≡ large → max (meaning ρ small) (meaning ρ large) ≡ meaning ρ large
fits-means ρ small large h = trans (sym (highest-means ρ small large)) (cong (meaning ρ) h)

-- Replacing level variables by levels
instantiated-from-means : ∀ ρ f l vs → meaning ρ (instantiated-from f l vs) ≡ max (meaning ρ l) (largest (λ v → meaning ρ (f v)) vs)
instantiated-from-means ρ f l [] = sym (max-zero _)
instantiated-from-means ρ f l ((v plus k) ∷ vs) = trans (instantiated-from-means ρ f (highest l (raised k (f v))) vs)
  (trans (cong (λ x → max x (largest (λ v → meaning ρ (f v)) vs)) (trans (highest-means ρ l (raised k (f v))) (cong (max (meaning ρ l)) (raised-means ρ k (f v)))))
    (max-assoc (meaning ρ l) _ _))

instantiated-means : ∀ ρ f l → meaning ρ (instantiated f l) ≡ meaning (λ v → meaning ρ (f v)) l
instantiated-means ρ f (level least vs) = trans (instantiated-from-means ρ f (fixed least) vs) (cong (λ x → max x (largest (λ v → meaning ρ (f v)) vs)) (fixed-means ρ least))
