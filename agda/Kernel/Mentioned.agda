module Kernel.Mentioned where

open import Equality
open import Syntax.Contexts using (Nat)
open import Kernel.Heff hiding (Int; each)
open import Kernel.IntervalCorrect
import Kernel.Interval as K

private variable
  A B : Set

-- Every element of a list satisfies P.
data Every (P : A → Prop) : List A → Prop where
  [] : Every P []
  _∷_ : ∀ {x xs} → P x → Every P xs → Every P (x ∷ xs)

first-of : {P : A → Prop} {x : A} {xs : List A} → Every P (x ∷ xs) → P x
first-of (p ∷ h) = p

rest-of : {P : A → Prop} {x : A} {xs : List A} → Every P (x ∷ xs) → Every P xs
rest-of (p ∷ h) = h

every-weaken : {P Q : A → Prop} → (∀ {x} → P x → Q x) → {xs : List A} → Every P xs → Every Q xs
every-weaken g [] = []
every-weaken g (p ∷ h) = g p ∷ every-weaken g h

module _ {P : A → Prop} where
  every-if : {b : Bool} {xs ys : List A} → Every P xs → Every P ys → Every P (if b then xs else ys)
  every-if {True} h k = h
  every-if {False} h k = k

  every-++ : {xs ys : List A} → Every P xs → Every P ys → Every P (xs ++ ys)
  every-++ [] k = k
  every-++ (p ∷ h) k = p ∷ every-++ h k

  every-kept : (f : A → Bool) {xs : List A} → Every P xs → Every P (list-keepIf f xs)
  every-kept f [] = []
  every-kept f (p ∷ h) = every-if (p ∷ every-kept f h) (every-kept f h)

  every-map : {Q : B → Prop} {f : A → B} → (∀ {x} → P x → Q (f x)) → {xs : List A} → Every P xs → Every Q (list-map f xs)
  every-map g [] = []
  every-map g (p ∷ h) = g p ∷ every-map g h

  every-concatMap : {Q : B → Prop} {f : A → List B} → (∀ {x} → P x → Every Q (f x)) → {xs : List A} → Every P xs → Every Q (list-concatMap f xs)
  every-concatMap g [] = []
  every-concatMap g (p ∷ h) = every-++' (g p) (every-concatMap g h)
    where
    every-++' : ∀ {Q : B → Prop} {xs ys : List B} → Every Q xs → Every Q ys → Every Q (xs ++ ys)
    every-++' [] k = k
    every-++' (p ∷ h) k = p ∷ every-++' h k

  folded : {Q : B → Prop} {f : B → A → B} → (∀ {y x} → Q y → P x → Q (f y x)) → {y : B} {xs : List A} → Q y → Every P xs → Q (list-foldl f y xs)
  folded g q [] = q
  folded {Q = Q} g q (p ∷ h) = folded {Q = Q} g (g q p) h

-- The variables that a point of the kernel mentions satisfy P. All operations on points keep this.
module Mentions (P : Nat → Prop) where
  Literal-in : K.Literal → Prop
  Literal-in l = P (K.levelOf l)

  Face-in : K.Face → Prop
  Face-in = Every Literal-in

  data Point-in : K.Interval → Prop where
    in-faces : ∀ {fs} → Every Face-in fs → Point-in (K.Join fs)

  private
    in-level : ∀ {m n} → m ≡ n → P n → P m
    in-level refl p = p

    opposite-level : ∀ l → K.levelOf (K.opposite l) ≡ K.levelOf l
    opposite-level l with parity l
    ... | even a b c = trans (cong K.levelOf (if-yes (cong (_== 0) a))) c
    ... | odd {m} a b c = trans (cong K.levelOf (if-no (cong (_== 0) a))) c

  opposite-in : ∀ {l} → Literal-in l → Literal-in (K.opposite l)
  opposite-in {l} = in-level (opposite-level l)

  dimension-in : ∀ {k} → P k → Point-in (K.dimension k)
  dimension-in {k} p = in-faces ((in-level (double-half k) p ∷ []) ∷ [])

  zero-in : Point-in K.zero
  zero-in = in-faces []

  one-in : Point-in K.one
  one-in = in-faces ([] ∷ [])

  faces-in : ∀ {r} → Point-in r → Every Face-in (K.facesOf r)
  faces-in (in-faces h) = h

  faceInterval-in : ∀ {f} → Face-in f → Point-in (K.faceInterval f)
  faceInterval-in h = in-faces (h ∷ [])

  mergeFaces-in : ∀ f g → Face-in f → Face-in g → Face-in (K.mergeFaces f g)
  mergeFaces-in [] g h k = k
  mergeFaces-in (a ∷ f) [] h k = h
  mergeFaces-in (a ∷ f) (b ∷ g) (p ∷ h) (q ∷ k) = step (compare a b) (mergeFaces-in f (b ∷ g) h (q ∷ k)) (mergeFaces-in f g h k) (mergeFaces-in (a ∷ f) g (p ∷ h) k)
    where
    step : ∀ o {xs ys zs} → Face-in xs → Face-in ys → Face-in zs → Face-in (case o less a ∷ xs equal a ∷ ys greater b ∷ zs)
    step LT x y z = p ∷ x
    step EQ x y z = p ∷ y
    step GT x y z = q ∷ z

  insertFace-in : ∀ {f fs} → Face-in f → Every Face-in fs → Every Face-in (K.insertFace f fs)
  insertFace-in p [] = p ∷ []
  insertFace-in {f} {g ∷ gs} p (q ∷ h) with K.compareFaces f g
  ... | LT = p ∷ q ∷ h
  ... | EQ = q ∷ h
  ... | GT = q ∷ insertFace-in p h

  addFace-in : ∀ {fs f} → Every Face-in fs → Face-in f → Every Face-in (K.addFace fs f)
  addFace-in h p = every-if h (insertFace-in p (every-kept _ h))

  fromFaces-in : ∀ {fs} → Every Face-in fs → Point-in (K.fromFaces fs)
  fromFaces-in h = in-faces (folded {Q = Every Face-in} addFace-in [] h)

  join-in : ∀ {r s} → Point-in r → Point-in s → Point-in (K.join r s)
  join-in (in-faces h) (in-faces k) = in-faces (folded {Q = Every Face-in} addFace-in h k)

  meet-in : ∀ {r s} → Point-in r → Point-in s → Point-in (K.meet r s)
  meet-in (in-faces h) (in-faces k) = fromFaces-in (every-concatMap (λ p → every-map (mergeFaces-in _ _ p) k) h)

  negateFace-in : ∀ {f} → Face-in f → Point-in (K.negateFace f)
  negateFace-in h = fromFaces-in (every-map (λ {l} p → opposite-in {l} p ∷ []) h)

  negate-in : ∀ {r} → Point-in r → Point-in (K.negate r)
  negate-in (in-faces h) = folded {Q = Point-in} (λ p q → meet-in p (negateFace-in q)) one-in h

  restrictFace-in : ∀ known {f} → Face-in f → Every Face-in (maybe [] (λ g → g ∷ []) (K.restrictFace known f))
  restrictFace-in known {f} h with list-any (K.contradicts known) f
  ... | True = []
  ... | False = every-kept _ h ∷ []

  restrict-in : ∀ known {r} → Point-in r → Point-in (K.restrict known r)
  restrict-in [] p = p
  restrict-in (l ∷ known) (in-faces h) = fromFaces-in (every-concatMap (restrictFace-in (l ∷ known)) h)

  solutions-in : ∀ {r} → Point-in r → Every Face-in (K.solutions r)
  solutions-in (in-faces h) = every-kept K.consistent h

-- Variables that satisfy P also satisfy Q.
point-weaken : {P Q : Nat → Prop} → (∀ n → P n → Q n) → ∀ {r} → Mentions.Point-in P r → Mentions.Point-in Q r
point-weaken h (Mentions.in-faces fs) = Mentions.in-faces (every-weaken (every-weaken λ {l} → h (K.levelOf l)) fs)

-- What a substitution puts for a variable
what-is-put : K.Substitution → Nat → K.Interval
what-is-put [] n = K.dimension n
what-is-put ((k , r) ∷ s) n = if k == n then r else what-is-put s n

-- For each variable that satisfies P it puts a point whose variables satisfy Q.
Puts-in : (Nat → Prop) → (Nat → Prop) → K.Substitution → Prop
Puts-in P Q s = ∀ n → P n → Mentions.Point-in Q (what-is-put s n)

module _ {P Q : Nat → Prop} where
  private
    module P = Mentions P
    module Q = Mentions Q

  puts-nothing : (∀ n → P n → Q n) → Puts-in P Q []
  puts-nothing h n p = Q.dimension-in (h n p)

  only-variable : ∀ {n} → Q.Point-in (K.dimension n) → Q n
  only-variable {n} (Q.in-faces ((p ∷ []) ∷ [])) = by (double-half n) p
    where
    by : ∀ {m} → m ≡ n → Q m → Q n
    by refl q = q

  nothing-put : Puts-in P Q [] → ∀ n → P n → Q n
  nothing-put h n p = only-variable (h n p)

  literal-put : ∀ s {l} → Q.Point-in (what-is-put s (K.levelOf l)) → Q.Point-in (K.imageOf s l)
  literal-put [] h = Q.in-faces ((only-variable h ∷ []) ∷ [])
  literal-put ((k , r) ∷ s) {l} h with k == K.levelOf l
  ... | False = literal-put s h
  ... | True with l % 2 == 1
  ...   | True = h
  ...   | False = Q.negate-in h

  substitute-in : ∀ {s r} → Puts-in P Q s → P.Point-in r → Q.Point-in (K.substitute s r)
  substitute-in {[]} h p = point-weaken (nothing-put h) p
  substitute-in {x ∷ s} h (P.in-faces fs) = folded {Q = Q.Point-in} (λ p f → Q.join-in p (face-put f)) Q.zero-in fs
    where
    face-put : ∀ {f} → P.Face-in f → Q.Point-in (list-foldl (λ acc l → K.meet acc (K.imageOf (x ∷ s) l)) K.one f)
    face-put f = folded {Q = Q.Point-in} (λ {y} {l} q k → Q.meet-in q (literal-put (x ∷ s) {l} (h (K.levelOf l) k))) Q.one-in f

andThen-in : ∀ {P Q R : Nat → Prop} s t → Puts-in P Q s → Puts-in Q R t → Puts-in P R (K.andThen s t)
andThen-in [] t h k n p = k n (nothing-put h n p)
andThen-in (x ∷ s) [] h k n p = point-weaken (nothing-put k) (h n p)
andThen-in {Q = Q} {R} (x ∷ s) (y ∷ t) h k n p = by (x ∷ s) (h n p)
  where
  by : ∀ s → Mentions.Point-in Q (what-is-put s n) → Mentions.Point-in R (what-is-put (list-map (λ (k , r) → (k , K.substitute (y ∷ t) r)) s ++ y ∷ t) n)
  by [] q = k n (only-variable {P = Q} q)
  by ((m , r) ∷ s) q with m == n
  ... | True = substitute-in k q
  ... | False = by s q
