module Kernel.LevelCorrect where

open import Equality using (_≡_; refl; cong; sym; trans)
open import Kernel.Heff
open import Terms.Larger using (larger)
open import Fragment.Contexts using (Nat; zero; suc)
open import Kernel.Level as K using (MkLevel)
open K.highest-parts using (merged)

-- What a level of the kernel is when each variable is a number. A definition with level variables stands for what it becomes at every
-- choice of numbers for them.
largest : (Nat → Nat) → List (Nat × Nat) → Nat
largest at [] = 0
largest at ((v , k) ∷ vs) = max (k + at v) (largest at vs)

level : (Nat → Nat) → K.Level → Nat
level at (MkLevel least vs) = max least (largest at vs)

-- Laws of max
max-suc : ∀ m n → max (suc m) (suc n) ≡ suc (max m n)
max-suc m n with compare m n
... | LT = refl
... | EQ = refl
... | GT = refl

max-left : ∀ n → max zero n ≡ n
max-left zero = refl
max-left (suc n) = refl

max-right : ∀ m → max m zero ≡ m
max-right zero = refl
max-right (suc m) = refl

max-larger : ∀ m n → max m n ≡ larger m n
max-larger zero n = max-left n
max-larger (suc m) zero = refl
max-larger (suc m) (suc n) = trans (max-suc m n) (cong suc (max-larger m n))

max-swap : ∀ m n → max m n ≡ max n m
max-swap zero n = trans (max-left n) (sym (max-right n))
max-swap (suc m) zero = refl
max-swap (suc m) (suc n) = trans (max-suc m n) (trans (cong suc (max-swap m n)) (sym (max-suc n m)))

max-regroup : ∀ k m n → max (max k m) n ≡ max k (max m n)
max-regroup zero m n = trans (cong (λ x → max x n) (max-left m)) (sym (max-left (max m n)))
max-regroup (suc k) zero n = cong (max (suc k)) (sym (max-left n))
max-regroup (suc k) (suc m) zero = max-right (max (suc k) (suc m))
max-regroup (suc k) (suc m) (suc n) = trans (cong (λ x → max x (suc n)) (max-suc k m)) (trans (max-suc (max k m) n)
  (trans (cong suc (max-regroup k m n)) (trans (sym (max-suc k (max m n))) (cong (max (suc k)) (sym (max-suc m n))))))

max-exchange : ∀ a b c d → max (max a b) (max c d) ≡ max (max a c) (max b d)
max-exchange a b c d = trans (max-regroup a b (max c d)) (trans (cong (max a) (trans (sym (max-regroup b c d)) (trans (cong (λ x → max x d) (max-swap b c)) (max-regroup c b d)))) (sym (max-regroup a c (max b d))))

+-zero : ∀ m → m + 0 ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-next : ∀ m n → m + suc n ≡ suc (m + n)
+-next zero n = refl
+-next (suc m) n = cong suc (+-next m n)

+-swap : ∀ m n → m + n ≡ n + m
+-swap zero n = sym (+-zero n)
+-swap (suc m) n = trans (cong suc (+-swap m n)) (sym (+-next n m))

+-regroup : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-regroup zero b c = refl
+-regroup (suc a) b c = cong suc (+-regroup a b c)

max-plus : ∀ k m n → k + max m n ≡ max (k + m) (k + n)
max-plus zero m n = refl
max-plus (suc k) m n = trans (cong suc (max-plus k m n)) (sym (max-suc (k + m) (k + n)))

plus-max : ∀ j k m → max j k + m ≡ max (j + m) (k + m)
plus-max j k m = trans (+-swap (max j k) m) (trans (max-plus m j k) (cong₂-max (+-swap m j) (+-swap m k)))
  where
  cong₂-max : ∀ {a b c d} → a ≡ b → c ≡ d → max a c ≡ max b d
  cong₂-max refl refl = refl

data Answer (b : Bool) : Set where
  yes : b ≡ True → Answer b
  no : b ≡ False → Answer b

answer : (b : Bool) → Answer b
answer True = yes refl
answer False = no refl

if-yes : {A : Set} {b : Bool} {x y : A} → b ≡ True → (if b then x else y) ≡ x
if-yes {b = True} e = refl

if-no : {A : Set} {b : Bool} {x y : A} → b ≡ False → (if b then x else y) ≡ y
if-no {b = False} e = refl

-- A number that is at most k does not change the largest.
within : ∀ k least m → (k >= least) ≡ True → max least (k + m) ≡ k + m
within k zero m e = max-left (k + m)
within (suc k) (suc least) m e = trans (max-suc least (k + m)) (cong suc (within k least m (lower k least e)))
  where
  lower : ∀ k least → (suc k >= suc least) ≡ True → (k >= least) ≡ True
  lower k least e = e

covered : Nat → List (Nat × Nat) → Bool
covered least = list-any (λ (_ , k) → k >= least)

small-least : ∀ at least vs → covered least vs ≡ True → max least (largest at vs) ≡ largest at vs
small-least at least ((v , k) ∷ vs) e with answer (k >= least)
... | yes a = trans (sym (max-regroup least (k + at v) (largest at vs))) (cong (λ x → max x (largest at vs)) (within k least (at v) a))
... | no a = trans (sym (max-regroup least (k + at v) (largest at vs))) (trans (cong (λ x → max x (largest at vs)) (max-swap least (k + at v)))
  (trans (max-regroup (k + at v) least (largest at vs)) (cong (max (k + at v)) (small-least at least vs (trans (sym (cong (_|| covered least vs) a)) e)))))

normal-right : ∀ at least vs → level at (K.normal least vs) ≡ max least (largest at vs)
normal-right at least vs with answer (covered least vs)
... | yes e = trans (cong (λ n → max n (largest at vs)) (if-yes e)) (trans (max-left (largest at vs)) (sym (small-least at least vs e)))
... | no e = cong (λ n → max n (largest at vs)) (if-no e)

-- Each function of the program does what it should to the numbers that its arguments stand for.
fixed-right : ∀ at n → level at (K.fixed n) ≡ n
fixed-right at n = max-right n

variable-right : ∀ at v → level at (K.level-variable v) ≡ at v
variable-right at v = trans (max-left (max (at v) 0)) (max-right (at v))

raised-right : ∀ at by l → level at (K.raised by l) ≡ level at l + by
raised-right at by (MkLevel least vs) = trans (normal-right at (least + by) (list-map (λ (v , k) → (v , k + by)) vs)) (all least vs)
  where
  all : ∀ least vs → max (least + by) (largest at (list-map (λ (v , k) → (v , k + by)) vs)) ≡ max least (largest at vs) + by
  all least [] = trans (max-right (least + by)) (cong (_+ by) (sym (max-right least)))
  all least ((v , k) ∷ vs) = trans (sym (max-regroup (least + by) ((k + by) + at v) (largest at (list-map (λ (v , k) → (v , k + by)) vs))))
    (trans (cong (λ x → max x (largest at (list-map (λ (v , k) → (v , k + by)) vs)))
      (trans (cong (max (least + by)) (trans (+-regroup k by (at v)) (trans (cong (k +_) (+-swap by (at v))) (sym (+-regroup k (at v) by))))) (sym (plus-max least (k + at v) by))))
    (trans (all (max least (k + at v)) vs) (cong (_+ by) (max-regroup least (k + at v) (largest at vs)))))

module _ (at : Nat → Nat) (m : Nat) (vs : List (Nat × Nat)) (n : Nat) (ws : List (Nat × Nat)) where
  private joined = merged m vs n ws

  merged-right : ∀ xs ys → largest at (joined xs ys) ≡ max (largest at xs) (largest at ys)
  merged-right [] ys = sym (max-left (largest at ys))
  merged-right (x ∷ xs) [] = sym (max-right (largest at (x ∷ xs)))
  merged-right ((v , j) ∷ xs) ((w , k) ∷ ys) = step (answer (v == w)) (answer (v < w))
    (merged-right xs ys) (merged-right xs ((w , k) ∷ ys)) (merged-right ((v , j) ∷ xs) ys)
    where
    a = largest at ((v , j) ∷ xs)
    b = largest at ((w , k) ∷ ys)
    step : Answer (v == w) → Answer (v < w) → largest at (joined xs ys) ≡ max (largest at xs) (largest at ys) →
      largest at (joined xs ((w , k) ∷ ys)) ≡ max (largest at xs) b → largest at (joined ((v , j) ∷ xs) ys) ≡ max a (largest at ys) →
      largest at (joined ((v , j) ∷ xs) ((w , k) ∷ ys)) ≡ max a b
    step (yes e) _ h _ _ = trans (cong (largest at) (if-yes e)) (trans (cong (max (max j k + at v)) h)
      (trans (cong (λ x → max x (max (largest at xs) (largest at ys))) (trans (plus-max j k (at v)) (cong (λ u → max (j + at v) (k + at u)) (same v w e))))
        (max-exchange (j + at v) (k + at w) (largest at xs) (largest at ys))))
    step (no e) (yes l) _ h _ = trans (cong (largest at) (trans (if-no e) (if-yes l))) (trans (cong (max (j + at v)) h)
      (sym (max-regroup (j + at v) (largest at xs) b)))
    step (no e) (no l) _ _ h = trans (cong (largest at) (trans (if-no e) (if-no l))) (trans (cong (max (k + at w)) h)
      (trans (sym (max-regroup (k + at w) a (largest at ys))) (trans (cong (λ x → max x (largest at ys)) (max-swap (k + at w) a)) (max-regroup a (k + at w) (largest at ys)))))

highest-right : ∀ at l k → level at (K.highest l k) ≡ max (level at l) (level at k)
highest-right at (MkLevel m vs) (MkLevel n ws) = trans (normal-right at (max m n) (merged m vs n ws vs ws))
  (trans (cong (max (max m n)) (merged-right at m vs n ws vs ws)) (max-exchange m n (largest at vs) (largest at ws)))

-- If the program says that two levels are the same, or that one fits in the other, it is so for every choice of numbers.
same-right : ∀ at (l k : K.Level) → (l == k) ≡ True → level at l ≡ level at k
same-right at l k e = cong (level at) (same l k e)

fitsIn-right : ∀ at small large → K.fitsIn small large ≡ True → max (level at small) (level at large) ≡ level at large
fitsIn-right at small large e = trans (sym (highest-right at small large)) (same-right at (K.highest small large) large e)

-- Replacing variables by levels
instantiated-right : ∀ at f l → level at (K.instantiated f l) ≡ level (λ v → level at (f v)) l
instantiated-right at f (MkLevel least vs) = trans (all (K.fixed least) vs) (cong (λ x → max x (largest (λ v → level at (f v)) vs)) (fixed-right at least))
  where
  all : ∀ l vs → level at (list-foldl (λ l (v , k) → K.highest l (K.raised k (f v))) l vs) ≡ max (level at l) (largest (λ v → level at (f v)) vs)
  all l [] = sym (max-right (level at l))
  all l ((v , k) ∷ vs) = trans (all (K.highest l (K.raised k (f v))) vs) (trans (cong (λ x → max x (largest (λ v → level at (f v)) vs))
      (trans (highest-right at l (K.raised k (f v))) (cong (max (level at l)) (trans (raised-right at k (f v)) (+-swap (level at (f v)) k)))))
    (max-regroup (level at l) (k + level at (f v)) (largest (λ v → level at (f v)) vs)))
