module Kernel.IntervalCorrect where

open import Agda.Builtin.Nat using (div-helper)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Covered using (∩-swap; ∩-regroup; ∪-over-∩; both; left; right)
open import Kernel.Heff hiding (Int; each)
import Kernel.Interval as K

-- What a face and a point of the kernel stand for, when each variable of the kernel stands for a place
module Meaning (at : Nat → Int Γ) where
  literal : K.Literal → Int Γ
  literal l = if l % 2 == 1 then at (K.levelOf l) else opposite (at (K.levelOf l))

  face : K.Face → Int Γ
  face [] = finish
  face (l ∷ f) = literal l ∩ face f

  faces : List K.Face → Int Γ
  faces [] = start
  faces (f ∷ fs) = face f ∪ faces fs

  point : K.Interval → Int Γ
  point (K.Join fs) = faces fs

-- Laws of places
cong₂ : {A B C : Set} (f : A → B → C) {x y : A} {u v : B} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

∪-same : (r : Int Γ) → r ∪ r ≡ r
∪-same r = ∪-absorbs r finish

∩-same : (r : Int Γ) → r ∩ r ≡ r
∩-same r = cong opposite (∪-same (opposite r))

∪-exchange : (r s t u : Int Γ) → (r ∪ s) ∪ (t ∪ u) ≡ (r ∪ t) ∪ (s ∪ u)
∪-exchange r s t u = trans (∪-regroup r s (t ∪ u)) (trans (cong (r ∪_) (trans (sym (∪-regroup s t u))
  (trans (cong (_∪ u) (∪-swap s t)) (∪-regroup t s u)))) (sym (∪-regroup r t (s ∪ u))))

∩-exchange : (r s t u : Int Γ) → (r ∩ s) ∩ (t ∩ u) ≡ (r ∩ t) ∩ (s ∩ u)
∩-exchange r s t u = cong opposite (∪-exchange (opposite r) (opposite s) (opposite t) (opposite u))

-- If r is within s, joining it to s changes nothing.
within : {r s : Int Γ} → r ∩ s ≡ r → r ∪ s ≡ s
within {r = r} {s} e = trans (cong (_∪ s) (trans (sym e) (∩-swap r s))) (trans (∪-swap (s ∩ r) s) (∪-absorbs s r))

data Either (P Q : Prop) : Prop where
  this : P → Either P Q
  that : Q → Either P Q

-- Answers of the program
data Compared : Nat → Nat → Ordering → Set where
  less : ∀ {m n} → Compared m n LT
  equal : ∀ {m} → Compared m m EQ
  greater : ∀ {m n} → Compared m n GT

compared : (m n : Nat) → Compared m n (compare m n)
compared zero zero = equal
compared zero (suc n) = less
compared (suc m) zero = greater
compared (suc m) (suc n) with compare m n | compared m n
... | LT | less = less
... | EQ | equal = equal
... | GT | greater = greater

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

not-no : {b : Bool} → not b ≡ False → b ≡ True
not-no {True} e = refl

first-no : {a b : Bool} → (a || b) ≡ False → a ≡ False
first-no {False} e = refl

second-no : {a b : Bool} → (a || b) ≡ False → b ≡ False
second-no {False} e = e

compareFaces-same : (f g : K.Face) → K.compareFaces f g ≡ EQ → f ≡ g
compareFaces-same [] [] e = refl
compareFaces-same (a ∷ f) (b ∷ g) e with compare a b | compared a b
... | EQ | equal = cong (a ∷_) (compareFaces-same f g e)

data FacesCompared (f g : K.Face) : Ordering → Set where
  before : FacesCompared f g LT
  alike : f ≡ g → FacesCompared f g EQ
  after : FacesCompared f g GT

faces-compared : (f g : K.Face) → FacesCompared f g (K.compareFaces f g)
faces-compared f g = by (K.compareFaces f g) (compareFaces-same f g)
  where
  by : (o : Ordering) → (o ≡ EQ → f ≡ g) → FacesCompared f g o
  by LT e = before
  by EQ e = alike (e refl)
  by GT e = after

-- A literal is 2 * n or 2 * n + 1, where n is its variable. The two stand for opposite places.
data Parity : Nat → Set where
  even : ∀ {l} → l % 2 ≡ 0 → (l + 1) % 2 ≡ 1 → (l + 1) / 2 ≡ l / 2 → Parity l
  odd : ∀ {l} → suc l % 2 ≡ 1 → l % 2 ≡ 0 → l / 2 ≡ suc l / 2 → Parity (suc l)

half-more : (k n j : Nat) → div-helper (suc k) 1 n j ≡ suc (div-helper k 1 n j)
half-more k zero j = refl
half-more k (suc n) zero = half-more (suc k) n 1
half-more k (suc n) (suc j) = half-more k n j

half-next : (l : Nat) → suc (suc l) / 2 ≡ suc (l / 2)
half-next l = half-more 0 l 1

parity : (l : Nat) → Parity l
parity zero = even refl refl refl
parity (suc zero) = odd refl refl refl
parity (suc (suc l)) with parity l
... | even a b c = even a b (trans (half-next (l + 1)) (trans (cong suc c) (sym (half-next l))))
... | odd {m} a b c = odd a b (trans (half-next m) (trans (cong suc c) (sym (half-next (suc m)))))

+-next : (m n : Nat) → m + suc n ≡ suc (m + n)
+-next zero n = refl
+-next (suc m) n = cong suc (+-next m n)

double-next : (k : Nat) → 2 * suc k + 1 ≡ suc (suc (2 * k + 1))
double-next k = cong (λ n → suc (n + 1)) (+-next k (k + 0))

double-odd : (k : Nat) → (2 * k + 1) % 2 ≡ 1
double-odd zero = refl
double-odd (suc k) = trans (cong (_% 2) (double-next k)) (double-odd k)

double-half : (k : Nat) → (2 * k + 1) / 2 ≡ k
double-half zero = refl
double-half (suc k) = trans (cong (_/ 2) (double-next k)) (trans (half-next (2 * k + 1)) (cong suc (double-half k)))

-- Each function of the program does what it should to the places that its arguments stand for.
module _ {Γ : Con} (at : Nat → Int Γ) where
  open Meaning at

  literal-odd : (l : K.Literal) → l % 2 ≡ 1 → literal l ≡ at (K.levelOf l)
  literal-odd l e = if-yes (cong (_== 1) e)

  literal-even : (l : K.Literal) → l % 2 ≡ 0 → literal l ≡ opposite (at (K.levelOf l))
  literal-even l e = if-no (cong (_== 1) e)

  opposite-right : (l : K.Literal) → literal (K.opposite l) ≡ opposite (literal l)
  opposite-right l with parity l
  ... | even a b c = trans (cong literal (if-yes (cong (_== 0) a))) (trans (literal-odd (l + 1) b) (trans (cong at c) (cong opposite (sym (literal-even l a)))))
  ... | odd {m} a b c = trans (cong literal (if-no (cong (_== 0) a))) (trans (literal-even m b) (trans (cong (λ n → opposite (at n)) c) (cong opposite (sym (literal-odd (suc m) a)))))

  zero-right : point K.zero ≡ start
  zero-right = refl

  one-right : point K.one ≡ finish
  one-right = refl

  dimension-right : (k : Nat) → point (K.dimension k) ≡ at k
  dimension-right k = trans (literal-odd (2 * k + 1) (double-odd k)) (cong at (double-half k))

  faceInterval-right : (f : K.Face) → point (K.faceInterval f) ≡ face f
  faceInterval-right f = refl

  mergeFaces-right : (f g : K.Face) → face (K.mergeFaces f g) ≡ face f ∩ face g
  mergeFaces-right [] g = refl
  mergeFaces-right (a ∷ f) [] = refl
  mergeFaces-right (a ∷ f) (b ∷ g) = step (compared a b) (mergeFaces-right f (b ∷ g)) (mergeFaces-right f g) (mergeFaces-right (a ∷ f) g)
    where
    step : ∀ {b o} → Compared a b o → face (K.mergeFaces f (b ∷ g)) ≡ face f ∩ face (b ∷ g) → face (K.mergeFaces f g) ≡ face f ∩ face g →
      face (K.mergeFaces (a ∷ f) g) ≡ face (a ∷ f) ∩ face g →
      face (case o less a ∷ K.mergeFaces f (b ∷ g) equal a ∷ K.mergeFaces f g greater b ∷ K.mergeFaces (a ∷ f) g) ≡ face (a ∷ f) ∩ face (b ∷ g)
    step {b} less h _ _ = trans (cong (literal a ∩_) h) (sym (∩-regroup (literal a) (face f) (face (b ∷ g))))
    step equal _ h _ = trans (cong₂ _∩_ (sym (∩-same (literal a))) h) (∩-exchange (literal a) (literal a) (face f) (face g))
    step {b} greater _ _ h = trans (cong (literal b ∩_) h) (trans (sym (∩-regroup (literal b) (face (a ∷ f)) (face g)))
      (trans (cong (_∩ face g) (∩-swap (literal b) (face (a ∷ f)))) (∩-regroup (face (a ∷ f)) (literal b) (face g))))

  -- A face that entails another one is within it.
  entails-right : (f g : K.Face) → K.entails f g ≡ True → face f ∩ face g ≡ face f
  entails-right f [] e = refl
  entails-right (a ∷ f) (b ∷ g) e with compare a b | compared a b
  ... | LT | less = trans (∩-regroup (literal a) (face f) (face (b ∷ g))) (cong (literal a ∩_) (entails-right f (b ∷ g) e))
  ... | EQ | equal = trans (∩-exchange (literal a) (face f) (literal a) (face g)) (cong₂ _∩_ (∩-same (literal a)) (entails-right f g e))

  insertFace-right : (f : K.Face) (fs : List K.Face) → faces (K.insertFace f fs) ≡ face f ∪ faces fs
  insertFace-right f [] = refl
  insertFace-right f (g ∷ gs) with K.compareFaces f g | faces-compared f g
  ... | LT | before = refl
  ... | EQ | alike refl = trans (cong (_∪ faces gs) (sym (∪-same (face f)))) (∪-regroup (face f) (face f) (faces gs))
  ... | GT | after = trans (cong (face g ∪_) (insertFace-right f gs)) (trans (sym (∪-regroup (face g) (face f) (faces gs)))
    (trans (cong (_∪ faces gs) (∪-swap (face g) (face f))) (∪-regroup (face f) (face g) (faces gs))))

  -- A face within one of the others is not needed.
  already : (f : K.Face) (fs : List K.Face) → list-any (K.entails f) fs ≡ True → faces fs ∪ face f ≡ faces fs
  already f (g ∷ gs) e with answer (K.entails f g)
  ... | yes h = trans (∪-regroup (face g) (faces gs) (face f)) (trans (cong (face g ∪_) (∪-swap (faces gs) (face f)))
    (trans (sym (∪-regroup (face g) (face f) (faces gs))) (cong (_∪ faces gs) (trans (∪-swap (face g) (face f)) (within {r = face f} {face g} (entails-right f g h))))))
  ... | no h = trans (∪-regroup (face g) (faces gs) (face f)) (cong (face g ∪_) (already f gs (trans (sym (cong (_|| list-any (K.entails f) gs) h)) e)))

  -- Nor are the faces within the new one.
  dropped : (f : K.Face) (fs : List K.Face) → face f ∪ faces (list-keepIf (λ g → not (K.entails g f)) fs) ≡ face f ∪ faces fs
  dropped f [] = refl
  dropped f (g ∷ gs) with answer (K.entails g f)
  ... | yes h = trans (cong (λ xs → face f ∪ faces xs) (if-no (cong not h))) (trans (dropped f gs)
    (trans (cong (_∪ faces gs) (trans (sym (within {r = face g} {face f} (entails-right g f h))) (∪-swap (face g) (face f)))) (∪-regroup (face f) (face g) (faces gs))))
  ... | no h = trans (cong (λ xs → face f ∪ faces xs) (if-yes (cong not h))) (trans (swapped (faces (list-keepIf (λ g → not (K.entails g f)) gs)))
    (trans (cong (face g ∪_) (dropped f gs)) (sym (swapped (faces gs)))))
    where
    swapped : (r : Int Γ) → face f ∪ (face g ∪ r) ≡ face g ∪ (face f ∪ r)
    swapped r = trans (sym (∪-regroup (face f) (face g) r)) (trans (cong (_∪ r) (∪-swap (face f) (face g))) (∪-regroup (face g) (face f) r))

  addFace-right : (fs : List K.Face) (f : K.Face) → faces (K.addFace fs f) ≡ faces fs ∪ face f
  addFace-right fs f with answer (list-any (K.entails f) fs)
  ... | yes e = trans (cong faces (if-yes e)) (sym (already f fs e))
  ... | no e = trans (cong faces (if-no e)) (trans (insertFace-right f (list-keepIf (λ g → not (K.entails g f)) fs)) (trans (dropped f fs) (∪-swap (face f) (faces fs))))

  addFaces-right : (fs gs : List K.Face) → faces (list-foldl K.addFace fs gs) ≡ faces fs ∪ faces gs
  addFaces-right fs [] = refl
  addFaces-right fs (g ∷ gs) = trans (addFaces-right (K.addFace fs g) gs) (trans (cong (_∪ faces gs) (addFace-right fs g)) (∪-regroup (faces fs) (face g) (faces gs)))

  fromFaces-right : (fs : List K.Face) → point (K.fromFaces fs) ≡ faces fs
  fromFaces-right fs = addFaces-right [] fs

  join-right : (r s : K.Interval) → point (K.join r s) ≡ point r ∪ point s
  join-right (K.Join xs) (K.Join ys) = addFaces-right xs ys

  ++-right : (fs gs : List K.Face) → faces (fs ++ gs) ≡ faces fs ∪ faces gs
  ++-right [] gs = refl
  ++-right (f ∷ fs) gs = trans (cong (face f ∪_) (++-right fs gs)) (sym (∪-regroup (face f) (faces fs) (faces gs)))

  meet-right : (r s : K.Interval) → point (K.meet r s) ≡ point r ∩ point s
  meet-right (K.Join xs) (K.Join ys) = trans (fromFaces-right (list-concatMap (λ a → list-map (K.mergeFaces a) ys) xs)) (all xs)
    where
    one-by-all : (a : K.Face) (ys : List K.Face) → faces (list-map (K.mergeFaces a) ys) ≡ face a ∩ faces ys
    one-by-all a [] = refl
    one-by-all a (y ∷ ys) = trans (cong₂ _∪_ (mergeFaces-right a y) (one-by-all a ys)) (sym (∩-over-∪ (face a) (face y) (faces ys)))
    all : (xs : List K.Face) → faces (list-concatMap (λ a → list-map (K.mergeFaces a) ys) xs) ≡ faces xs ∩ faces ys
    all [] = refl
    all (x ∷ xs) = trans (++-right (list-map (K.mergeFaces x) ys) (list-concatMap (λ a → list-map (K.mergeFaces a) ys) xs))
      (trans (cong₂ _∪_ (one-by-all x ys) (all xs)) (sym (∪-over-∩ (face x) (faces xs) (faces ys))))

  negateFace-right : (f : K.Face) → point (K.negateFace f) ≡ opposite (face f)
  negateFace-right f = trans (fromFaces-right (list-map (λ l → K.opposite l ∷ []) f)) (each f)
    where
    each : (f : K.Face) → faces (list-map (λ l → K.opposite l ∷ []) f) ≡ opposite (face f)
    each [] = refl
    each (l ∷ f) = cong₂ _∪_ (opposite-right l) (each f)

  negate-right : (r : K.Interval) → point (K.negate r) ≡ opposite (point r)
  negate-right (K.Join fs) = each K.one fs
    where
    each : (r : K.Interval) (fs : List K.Face) → point (list-foldl (λ acc f → K.meet acc (K.negateFace f)) r fs) ≡ point r ∩ opposite (faces fs)
    each r [] = refl
    each r (f ∷ fs) = trans (each (K.meet r (K.negateFace f)) fs) (trans (cong (_∩ opposite (faces fs)) (trans (meet-right r (K.negateFace f)) (cong (point r ∩_) (negateFace-right f))))
      (∩-regroup (point r) (opposite (face f)) (opposite (faces fs))))

  -- If the program says that two points are the same, they are.
  sameInterval-right : (r s : K.Interval) → K.sameInterval r s ≡ True → point r ≡ point s
  sameInterval-right (K.Join xs) (K.Join ys) e = cong faces (same xs ys e)

  isOne-right : (r : K.Interval) → K.isOne r ≡ True → point r ≡ finish
  isOne-right (K.Join ([] ∷ [])) e = refl

  isZero-right : (r : K.Interval) → K.isZero r ≡ True → point r ≡ start
  isZero-right (K.Join []) e = refl

  -- What is found in a list stands for a part of the face.
  found : (l : K.Literal) (f : K.Face) → list-elem l f ≡ True → face f ≡ finish → literal l ≡ finish
  found l (k ∷ f) e h with answer (l == k)
  ... | yes a = trans (cong literal (same l k a)) (left {r = literal k} {face f} h)
  ... | no a = found l f (trans (sym (cong (_|| list-elem l f) a)) e) (right {r = literal k} {face f} h)

  contradicts-right : (known : K.Face) (l : K.Literal) → K.contradicts known l ≡ True → face known ≡ finish → literal l ≡ start
  contradicts-right known l e h = cong opposite (trans (sym (opposite-right l)) (found (K.opposite l) known e h))

  one-contradicts : (known f : K.Face) → list-any (K.contradicts known) f ≡ True → face known ≡ finish → face f ≡ start
  one-contradicts known (l ∷ f) e h with answer (K.contradicts known l)
  ... | yes a = cong (_∩ face f) (contradicts-right known l a h)
  ... | no a = cong (literal l ∩_) (one-contradicts known f (trans (sym (cong (_|| list-any (K.contradicts known) f) a)) e) h)

  -- A face that is not consistent holds nowhere, unless the start is the finish.
  consistent-right : (f : K.Face) → K.consistent f ≡ False → face f ≡ finish → start {Γ} ≡ finish
  consistent-right f e h = trans (sym (one-contradicts f f (not-no e) h)) h

  -- Where the known face holds, a restricted face is the same as before. If nothing is left of it, it is at the start.
  restrictFace-right : (known f : K.Face) → face known ≡ finish → faces (maybe [] (λ g → g ∷ []) (K.restrictFace known f)) ≡ face f
  restrictFace-right known f h with answer (list-any (K.contradicts known) f)
  ... | yes e = trans (cong (λ m → faces (maybe [] (λ g → g ∷ []) m)) (if-yes e)) (sym (one-contradicts known f e h))
  ... | no e = trans (cong (λ m → faces (maybe [] (λ g → g ∷ []) m)) (if-no e)) (rest f)
    where
    rest : (f : K.Face) → face (list-dropIf (λ l → list-elem l known) f) ≡ face f
    rest [] = refl
    rest (l ∷ f) with answer (list-elem l known)
    ... | yes a = trans (cong face (if-no (cong not a))) (trans (rest f) (cong (_∩ face f) (sym (found l known a h))))
    ... | no a = trans (cong face (if-yes (cong not a))) (cong (literal l ∩_) (rest f))

  concatMap-right : (k : K.Face → List K.Face) → (∀ f → faces (k f) ≡ face f) → (fs : List K.Face) → faces (list-concatMap k fs) ≡ faces fs
  concatMap-right k h [] = refl
  concatMap-right k h (f ∷ fs) = trans (++-right (k f) (list-concatMap k fs)) (cong₂ _∪_ (h f) (concatMap-right k h fs))

  restrict-right : (known : K.Face) (r : K.Interval) → face known ≡ finish → point (K.restrict known r) ≡ point r
  restrict-right [] r h = refl
  restrict-right (l ∷ known) (K.Join fs) h = trans (fromFaces-right (list-concatMap _ fs)) (concatMap-right _ (λ f → restrictFace-right (l ∷ known) f h) fs)

  -- If a face of a point holds, it is one of its solutions, unless the start is the finish.
  solutions-right : (r : K.Interval) (f : K.Face) → list-elem f (K.facesOf r) ≡ True → face f ≡ finish →
    Either (start {Γ} ≡ finish) (list-elem f (K.solutions r) ≡ True)
  solutions-right (K.Join fs) f e h with answer (K.consistent f)
  ... | no a = this (consistent-right f a h)
  ... | yes a = that (kept fs e)
    where
    kept : (fs : List K.Face) → list-elem f fs ≡ True → list-elem f (list-keepIf K.consistent fs) ≡ True
    kept (g ∷ gs) e with answer (f == g)
    ... | yes b = trans (cong (list-elem f) (if-yes (trans (cong K.consistent (sym (same f g b))) a))) (cong (_|| list-elem f (list-keepIf K.consistent gs)) b)
    ... | no b with answer (K.consistent g)
    ...   | yes c = trans (cong (list-elem f) (if-yes c)) (trans (cong (_|| list-elem f (list-keepIf K.consistent gs)) b) (kept gs (trans (sym (cong (_|| list-elem f gs) b)) e)))
    ...   | no c = trans (cong (list-elem f) (if-no c)) (kept gs (trans (sym (cong (_|| list-elem f gs) b)) e))

-- A variable that is not mentioned can stand for anything.
mentions-right : (k : Nat) (at at' : Nat → Int Γ) → (∀ n → (n == k) ≡ False → at n ≡ at' n) →
  (f : K.Face) → K.mentions k f ≡ False → Meaning.face at f ≡ Meaning.face at' f
mentions-right k at at' h [] e = refl
mentions-right k at at' h (l ∷ f) e = cong₂ _∩_ (cong (λ r → if l % 2 == 1 then r else opposite r) (h (K.levelOf l) (first-no e)))
  (mentions-right k at at' h f (second-no {K.levelOf l == k} e))

-- What the variables stand for after a substitution
put : (Nat → Int Γ) → K.Substitution → Nat → Int Γ
put at [] n = at n
put at ((k , r) ∷ s) n = if k == n then Meaning.point at r else put at s n

module _ {Γ : Con} (at : Nat → Int Γ) where
  open Meaning at
  private module After (s : K.Substitution) = Meaning (put at s)

  imageOf-right : (s : K.Substitution) (l : K.Literal) → point (K.imageOf s l) ≡ After.literal s l
  imageOf-right [] l = refl
  imageOf-right ((k , r) ∷ s) l with answer (k == K.levelOf l)
  ... | no a = trans (cong point (if-no a)) (trans (imageOf-right s l) (cong (λ r → if l % 2 == 1 then r else opposite r) (sym (if-no a))))
  ... | yes a = trans (cong point (if-yes a)) (trans by-side (cong (λ r → if l % 2 == 1 then r else opposite r) (sym (if-yes a))))
    where
    by-side : point (if l % 2 == 1 then r else K.negate r) ≡ (if l % 2 == 1 then point r else opposite (point r))
    by-side with l % 2 == 1
    ... | True = refl
    ... | False = negate-right at r

  substitute-right : (s : K.Substitution) (r : K.Interval) → point (K.substitute s r) ≡ After.point s r
  substitute-right [] r = refl
  substitute-right (x ∷ s) (K.Join fs) = all K.zero fs
    where
    image : (r : K.Interval) (f : K.Face) → point (list-foldl (λ acc l → K.meet acc (K.imageOf (x ∷ s) l)) r f) ≡ point r ∩ After.face (x ∷ s) f
    image r [] = refl
    image r (l ∷ f) = trans (image (K.meet r (K.imageOf (x ∷ s) l)) f) (trans (cong (_∩ After.face (x ∷ s) f)
      (trans (meet-right at r (K.imageOf (x ∷ s) l)) (cong (point r ∩_) (imageOf-right (x ∷ s) l)))) (∩-regroup (point r) (After.literal (x ∷ s) l) (After.face (x ∷ s) f)))
    all : (r : K.Interval) (fs : List K.Face) →
      point (list-foldl (λ acc f → K.join acc (list-foldl (λ acc l → K.meet acc (K.imageOf (x ∷ s) l)) K.one f)) r fs) ≡ point r ∪ After.faces (x ∷ s) fs
    all r [] = refl
    all r (f ∷ fs) = trans (all (K.join r (list-foldl (λ acc l → K.meet acc (K.imageOf (x ∷ s) l)) K.one f)) fs)
      (trans (cong (_∪ After.faces (x ∷ s) fs) (trans (join-right at r (list-foldl (λ acc l → K.meet acc (K.imageOf (x ∷ s) l)) K.one f)) (cong (point r ∪_) (image K.one f))))
        (∪-regroup (point r) (After.face (x ∷ s) f) (After.faces (x ∷ s) fs)))

  -- Substituting s and then t puts what t gives into what s gives.
  andThen-right : (s t : K.Substitution) (n : Nat) → put at (K.andThen s t) n ≡ put (put at t) s n
  andThen-right [] t n = refl
  andThen-right (x ∷ s) [] n = refl
  andThen-right (x ∷ s) (y ∷ t) n = each (x ∷ s)
    where
    each : (s : K.Substitution) → put at (list-map (λ (k , r) → (k , K.substitute (y ∷ t) r)) s ++ y ∷ t) n ≡ put (put at (y ∷ t)) s n
    each [] = refl
    each ((k , r) ∷ s) with k == n
    ... | True = substitute-right (y ∷ t) r
    ... | False = each s

-- In the context of a face, points that are restricted to it are the same as before.
on-known : (at : Nat → Int Γ) (known : K.Face) (r : K.Interval) →
  Meaning.point (λ n → at n [ pF {r = Meaning.face at known} ]I) (K.restrict known r) ≡ Meaning.point at r [ pF {r = Meaning.face at known} ]I
on-known {Γ = Γ} at known r = trans (restrict-right (λ n → at n [ pF ]I) known r (trans (sym (face-moved known)) on-face)) (sym (point-moved r))
  where
  literal-moved : (l : K.Literal) → Meaning.literal at l [ pF {r = Meaning.face at known} ]I ≡ Meaning.literal (λ n → at n [ pF {r = Meaning.face at known} ]I) l
  literal-moved l with l % 2 == 1
  ... | True = refl
  ... | False = refl
  face-moved : (f : K.Face) → Meaning.face at f [ pF {r = Meaning.face at known} ]I ≡ Meaning.face (λ n → at n [ pF {r = Meaning.face at known} ]I) f
  face-moved [] = refl
  face-moved (l ∷ f) = cong₂ _∩_ (literal-moved l) (face-moved f)
  point-moved : (r : K.Interval) → Meaning.point at r [ pF {r = Meaning.face at known} ]I ≡ Meaning.point (λ n → at n [ pF {r = Meaning.face at known} ]I) r
  point-moved (K.Join []) = refl
  point-moved (K.Join (f ∷ fs)) = cong₂ _∪_ (face-moved f) (point-moved (K.Join fs))
