module Assignments (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Cubes.Cube Variables
open import Covered Variables

data Bool : Set where
  yes no : Bool

infixr 6 _or_
_or_ : Bool → Bool → Bool
yes or b = yes
no or b = b

infixr 7 _and_
_and_ : Bool → Bool → Bool
yes and b = b
no and b = no

data ⊥ᵖ : Prop where

-- Whether a place is at the finish, and whether its opposite is. Nothing says that only one of them holds.
record Four : Set where
  constructor four
  field
    pos neg : Bool
open Four public

swap : Four → Four
swap v = four (neg v) (pos v)

join meet : Four → Four → Four
join v w = four (pos v or pos w) (neg v and neg w)
meet v w = four (pos v and pos w) (neg v or neg w)

at-start at-finish neither either-way : Four
at-start = four no yes
at-finish = four yes no
neither = four no no
either-way = four yes yes

-- An assignment gives such a value to every place of a cube, and nothing to its variables.
record Nothing : Set where
  constructor nothing-given

infixl 5 _&_
record _∧_ (A B : Set) : Set where
  constructor _&_
  field
    earlier : A
    latest : B
open _∧_ public

Env : Cube → Set
Env ∙ = Nothing
Env (Ψ +) = Env Ψ ∧ Four
Env (Ψ & A [ o ]) = Env Ψ

Value : Cube → Set
Value Ψ = Env Ψ → Four

bottom : ∀ Ψ → Env Ψ
bottom ∙ = nothing-given
bottom (Ψ +) = bottom Ψ & neither
bottom (Ψ & A [ o ]) = bottom Ψ

private variable
  Φ Ψ Ω : Cube

-- How a place of a cube is made, together with its value
data Shape : (Ψ : Cube) → Int (cube Ψ) → Value Ψ → Prop where
  start-shape : Shape Ψ start (λ _ → at-start)
  finish-shape : Shape Ψ finish (λ _ → at-finish)
  newest-shape : Shape (Ψ +) qI latest
  opposite-newest : Shape (Ψ +) (opposite qI) (λ e → swap (latest e))
  older-shape : {r : Int (cube Ψ)} {v : Value Ψ} → Shape Ψ r v → Shape (Ψ +) (r [ pI ]I) (λ e → v (earlier e))
  under-shape : {A : Ty (cube Ψ) i} {o : Variables} {r : Int (cube Ψ)} {v : Value Ψ} → Shape Ψ r v → Shape (Ψ & A [ o ]) (r [ p ]I) v
  union-shape : {r s : Int (cube Ψ)} {v w : Value Ψ} → Shape Ψ r v → Shape Ψ s w → Shape Ψ (r ∪ s) (λ e → join (v e) (w e))
  meet-shape : {r s : Int (cube Ψ)} {v w : Value Ψ} → Shape Ψ r v → Shape Ψ s w → Shape Ψ (r ∩ s) (λ e → meet (v e) (w e))

opposite-shape : {r : Int (cube Ψ)} {v : Value Ψ} → Shape Ψ r v → Shape Ψ (opposite r) (λ e → swap (v e))
opposite-shape start-shape = finish-shape
opposite-shape finish-shape = start-shape
opposite-shape newest-shape = opposite-newest
opposite-shape opposite-newest = newest-shape
opposite-shape (older-shape k) = older-shape (opposite-shape k)
opposite-shape (under-shape k) = under-shape (opposite-shape k)
opposite-shape (union-shape k l) = meet-shape (opposite-shape k) (opposite-shape l)
opposite-shape (meet-shape k l) = union-shape (opposite-shape k) (opposite-shape l)

-- Replacements of places whose values are known
data Known (Φ : Cube) : (Ψ : Cube) → Φ ⇒ Ψ → (Env Φ → Env Ψ) → Prop where
  none-known : {γ : Φ ⇒ ∙} → Known Φ ∙ γ (λ _ → nothing-given)
  one-more : {γ : Φ ⇒ Ψ +} {e : Env Φ → Env Ψ} {v : Value Φ} → Known Φ Ψ (pI ∘ γ) e → Shape Φ (qI [ γ ]I) v → Known Φ (Ψ +) γ (λ x → e x & v x)
  one-below : {A : Ty (cube Ψ) i} {o : Variables} {γ : Φ ⇒ Ψ & A [ o ]} {e : Env Φ → Env Ψ} → Known Φ Ψ (p ∘ γ) e → Known Φ (Ψ & A [ o ]) γ e

shape-replaced : {r : Int (cube Ψ)} {v : Value Ψ} {γ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} → Shape Ψ r v → Known Φ Ψ γ e → Shape Φ (r [ γ ]I) (λ x → v (e x))
shape-replaced start-shape g = start-shape
shape-replaced finish-shape g = finish-shape
shape-replaced newest-shape (one-more g l) = l
shape-replaced opposite-newest (one-more g l) = opposite-shape l
shape-replaced (older-shape k) (one-more g l) = shape-replaced k g
shape-replaced (under-shape k) (one-below g) = shape-replaced k g
shape-replaced (union-shape k l) g = union-shape (shape-replaced k g) (shape-replaced l g)
shape-replaced (meet-shape k l) g = meet-shape (shape-replaced k g) (shape-replaced l g)

known-older : {γ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} → Known Φ Ψ γ e → Known (Φ +) Ψ (γ ∘ pI) (λ x → e (earlier x))
known-older none-known = none-known
known-older (one-more g l) = one-more (known-older g) (older-shape l)
known-older (one-below g) = one-below (known-older g)

known-under : {A : Ty (cube Φ) i} {o : Variables} {γ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} → Known Φ Ψ γ e → Known (Φ & A [ o ]) Ψ (γ ∘ p) e
known-under none-known = none-known
known-under (one-more g l) = one-more (known-under g) (under-shape l)
known-under (one-below g) = one-below (known-under g)

known-id : ∀ Ψ → Known Ψ Ψ id (λ x → x)
known-id ∙ = none-known
known-id (Ψ +) = one-more (known-older (known-id Ψ)) newest-shape
known-id (Ψ & A [ o ]) = one-below (known-under (known-id Ψ))

-- A replacement that keeps the newest place
known-along : {γ : Φ ⇒ Ψ} {e : Env Φ → Env Ψ} → Known Φ Ψ γ e → Known (Φ +) (Ψ +) (γ ↑I) (λ x → e (earlier x) & latest x)
known-along g = one-more (known-older g) newest-shape

or-left : {a b : Bool} → a ≡ yes → a or b ≡ yes
or-left refl = refl

or-right : {a b : Bool} → b ≡ yes → a or b ≡ yes
or-right {yes} refl = refl
or-right {no} refl = refl

no-left : {a b : Bool} → a ≡ no → a and b ≡ no
no-left refl = refl

no-right : {a b : Bool} → b ≡ no → a and b ≡ no
no-right {yes} refl = refl
no-right {no} refl = refl

both-no : {a b : Bool} → a ≡ no → b ≡ no → a or b ≡ no
both-no refl refl = refl

both-yes : {a b : Bool} → a ≡ yes → b ≡ yes → a and b ≡ yes
both-yes refl refl = refl

from-or : {a b : Bool} {P : Prop} → (a ≡ yes → P) → (b ≡ yes → P) → a or b ≡ yes → P
from-or {yes} f g e = f refl
from-or {no} f g e = g e

from-and : {a b : Bool} {P : Prop} → (a ≡ yes → b ≡ yes → P) → a and b ≡ yes → P
from-and {yes} f e = f refl e

data Sure (v : Four) : Prop where
  sure : pos v ≡ yes → neg v ≡ no → Sure v

-- A place that is at the finish when nothing is known is the finish, and has the value of the finish everywhere.
is-finish : {r : Int (cube Ψ)} {v : Value Ψ} → Shape Ψ r v → pos (v (bottom Ψ)) ≡ yes → r ≡ finish
is-finish finish-shape e = refl
is-finish (older-shape k) e = cong (_[ pI ]I) (is-finish k e)
is-finish (under-shape k) e = cong (_[ p ]I) (is-finish k e)
is-finish (union-shape {r = r} {s} k l) = from-or (λ e → cong (_∪ s) (is-finish k e)) (λ e → cong (r ∪_) (is-finish l e))
is-finish (meet-shape {s = s} k l) = from-and (λ e e' → trans (cong (_∩ s) (is-finish k e)) (is-finish l e'))

sure-finish : {r : Int (cube Ψ)} {v : Value Ψ} → Shape Ψ r v → pos (v (bottom Ψ)) ≡ yes → ∀ x → Sure (v x)
sure-finish finish-shape e x = sure refl refl
sure-finish (older-shape k) e x = sure-finish k e (earlier x)
sure-finish (under-shape k) e x = sure-finish k e x
sure-finish (union-shape {v = v} {w} k l) e x = from-or (λ e → left-sure (sure-finish k e x)) (λ e → right-sure (sure-finish l e x)) e
  where
  left-sure : Sure (v x) → Sure (join (v x) (w x))
  left-sure (sure a b) = sure (or-left a) (no-left b)
  right-sure : Sure (w x) → Sure (join (v x) (w x))
  right-sure (sure a b) = sure (or-right a) (no-right b)
sure-finish (meet-shape {v = v} {w} k l) e x = from-and (λ e e' → both-sure (sure-finish k e x) (sure-finish l e' x)) e
  where
  both-sure : Sure (v x) → Sure (w x) → Sure (meet (v x) (w x))
  both-sure (sure a b) (sure c d) = sure (both-yes a c) (both-no b d)

shape-covered : {r : Int (cube Ψ)} {v : Value Ψ} → Shape Ψ r v → Covered Ψ r
shape-covered start-shape = covered-plain plain-start
shape-covered finish-shape = covered-plain plain-finish
shape-covered newest-shape = covered-plain newest-place
shape-covered opposite-newest = covered-opposite {r = qI} (covered-plain newest-place)
shape-covered (older-shape {r = r} k) Φ γ (g , l) = shape-covered k Φ (pI ∘ γ) g
shape-covered (under-shape {r = r} k) Φ γ (under g) = shape-covered k Φ (p ∘ γ) g
shape-covered (union-shape {r = r} {s} k l) = covered-∪ {r = r} {s} (shape-covered k) (shape-covered l)
shape-covered (meet-shape {r = r} {s} k l) = covered-∩ {r = r} {s} (shape-covered k) (shape-covered l)

-- The value where a place is reached at every point of the line: the newest place helps neither side.
throughout : Value (Ψ +) → Value Ψ
throughout v x = four (pos (v (x & neither))) (neg (v (x & either-way)))

always-shape : {r : Int (cube (Ψ +))} {v : Value (Ψ +)} → Shape (Ψ +) r v → Shape Ψ (always r) (throughout {Ψ} v)
always-shape start-shape = start-shape
always-shape finish-shape = finish-shape
always-shape newest-shape = start-shape
always-shape opposite-newest = start-shape
always-shape (older-shape k) = k
always-shape (union-shape k l) = union-shape (always-shape k) (always-shape l)
always-shape (meet-shape k l) = meet-shape (always-shape k) (always-shape l)

known-rest : {γ : Φ ⇒ Ψ +} {e : Env Φ → Env (Ψ +)} → Known Φ (Ψ +) γ e → Known Φ Ψ (pI ∘ γ) (λ x → earlier (e x))
known-rest (one-more g l) = g

known-under-rest : {A : Ty (cube Ψ) i} {o : Variables} {γ : Φ ⇒ Ψ & A [ o ]} {e : Env Φ → Env Ψ} → Known Φ (Ψ & A [ o ]) γ e → Known Φ Ψ (p ∘ γ) e
known-under-rest (one-below g) = g

known-last : {γ : Φ ⇒ Ψ +} {e : Env Φ → Env (Ψ +)} → Known Φ (Ψ +) γ e → Shape Φ (qI [ γ ]I) (λ x → latest (e x))
known-last (one-more g l) = l
