open import Fragment.Contexts

module Fragment.Shapes (Ω : Con) where

open import Equality
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Places
open import Fragment.Universes
open import Terms.Larger
open import Fragment.Model.Sorts
import Fragment.Model.Substitutions
import Fragment.Model.Contexts
import Fragment.Model.Places
import Fragment.Model.Lifting
import Fragment.Model.Functions
import Fragment.Model.Pairs
import Fragment.Model.Paths
import Fragment.Model.Universes

lev : Nat → Level
lev zero = lzero
lev (suc i) = lsuc (lev i)

next-level : {a : Level} (b c : Level) → a ≡ b ⊔ c → lsuc a ≡ lsuc b ⊔ lsuc c
next-level b c refl = refl

lev-larger : ∀ i j → lev (larger i j) ≡ lev i ⊔ lev j
lev-larger zero j = refl
lev-larger (suc i) zero = refl
lev-larger (suc i) (suc j) = next-level (lev i) (lev j) (lev-larger i j)
{-# REWRITE lev-larger #-}

-- How a type is built
data Form (i : Nat) : Set where
  functions pairs : ∀ {m n} (A : Ty Ω m) → Ty (Ω ▷ A) n → Form i
  paths : (A : Ty (Ω ▷I) i) → Tm Ω (A [ ⟨ start ⟩I ]T) → Tm Ω (A [ ⟨ finish ⟩I ]T) → Form i
  universe other : Form i

-- What a type stands for: how it is built, and a set of values for each of its terms. One value is chosen for each term, and a variable stands
-- for that one.
record Shape (i : Nat) (X : Ty Ω i) : Set (lsuc (lev i)) where
  constructor shape
  field
    form : Form i
    Values : Tm Ω X → Set (lev i)
    some : ∀ t → Values t
open Shape

-- Whether a place is known to be one of the ends
data End (r : Int Ω) : Set where
  at-start : r ≡ start → End r
  at-finish : r ≡ finish → End r
  between : End r

record Worlds (Γ : Con) : Setω₁ where
  constructor worlds
  field
    World : Sub Ω Γ → Setω
    some-world : ∀ γ → World γ
open Worlds

record Change (Δᴹ : Worlds Δ) (Γᴹ : Worlds Γ) (σ : Sub Δ Γ) : Setω where
  constructor change
  field go : ∀ γ → World Δᴹ γ → World Γᴹ (σ ∘ γ)
open Change

record Shapes (Γᴹ : Worlds Γ) (i : Nat) (A : Ty Γ i) : Setω where
  constructor shapes
  field at : ∀ γ → World Γᴹ γ → Shape i (A [ γ ]T)
open Shapes

record Value (Γᴹ : Worlds Γ) {A : Ty Γ i} (Aᴹ : Shapes Γᴹ i A) (t : Tm Γ A) : Setω where
  constructor value
  field of : ∀ γ (x : World Γᴹ γ) → Values (at Aᴹ γ x) (t [ γ ] refl)
open Value

record Ends (Γᴹ : Worlds Γ) (r : Int Γ) : Setω where
  constructor ends
  field end : ∀ γ → World Γᴹ γ → End (r [ γ ]I)
open Ends

sorts : Sorts
sorts = record { Conᴹ = Worlds ; Subᴹ = Change ; Tyᴹ = Shapes ; Tmᴹ = Value ; Intᴹ = Ends }

open Sorts sorts
open Fragment.Model.Substitutions sorts

-- A term in another writing of its type
at-type : {X Y : Ty Ω i} → Y ≡ X → Tm Ω X → Tm Ω Y
at-type e u = u [ id ] e

-- Values of a term are values of every term that is the same.
carried : {Γᴹ : Worlds Γ} {A B : Ty Γ i} {Aᴹ : Shapes Γᴹ i A} {Bᴹ : Shapes Γᴹ i B} (e : Bᴹ is Aᴹ) → ∀ γ (x : World Γᴹ γ) {u : Tm Ω (A [ γ ]T)} {w : Tm Ω (B [ γ ]T)} →
  at-type (cong (_[ γ ]T) (fstω e)) u ≡ w → Values (at Aᴹ γ x) u → Values (at Bᴹ γ x) w
carried {Bᴹ = Bᴹ} e γ x {u} h v = carry₀ (λ w _ → Values (at Bᴹ γ x) w) (carry (λ X k → Values (at (snd X) γ x) (at-type (cong (_[ γ ]T) (sym (fstω k))) u)) v (symω e)) h

q-written : {A : Ty Γ i} {X : Ty (Γ ▷ A) i} (e : X ≡ A [ p ]T) (γ : Sub Ω (Γ ▷ A)) → at-type (cong (_[ γ ]T) e) (q {A = A} refl [ γ ] refl) ≡ q e [ γ ] refl
q-written refl γ = refl

moved-written : {A : Ty Γ i} {t : Tm Γ A} {X : Ty Δ i} {σ : Sub Δ Γ} (e : X ≡ A [ σ ]T) (γ : Sub Ω Δ) → at-type (cong (_[ γ ]T) e) (t [ σ ∘ γ ] refl) ≡ (t [ σ ] e) [ γ ] refl
moved-written refl γ = refl

newest-written : {A : Ty Γ i} {X : Ty Δ i} {σ : Sub Δ Γ} {t : Tm Δ X} (e : X ≡ A [ σ ]T) (γ : Sub Ω Δ) →
  at-type (cong (_[ γ ]T) (sym e)) (t [ γ ] refl) ≡ q {A = A} refl [ (σ , t [ e ]) ∘ γ ] refl
newest-written refl γ = refl

substitutions : Substitutions
substitutions = record
  { idᴹ = change λ γ x → x ; _∘ᴹ_ = λ {σ = σ} {δ = δ} σᴹ δᴹ → change λ γ x → go σᴹ (δ ∘ γ) (go δᴹ γ x)
  ; _[_]Tᴹ = λ {σ = σ} Aᴹ σᴹ → shapes λ γ x → at Aᴹ (σ ∘ γ) (go σᴹ γ x)
  ; _[_]ᴹ_ = λ {t = t} {σ = σ} tᴹ σᴹ e → value λ γ x → carried e γ x (moved-written {t = t} {σ = σ} (fstω e) γ) (of tᴹ (σ ∘ γ) (go σᴹ γ x))
  ; _[_]Iᴹ = λ {σ = σ} rᴹ σᴹ → ends λ γ x → end rᴹ (σ ∘ γ) (go σᴹ γ x)
  ; assᴹ = refl ; idlᴹ = refl ; idrᴹ = refl ; [id]Tᴹ = refl ; [∘]Tᴹ = refl ; [id]Iᴹ = refl ; [∘]Iᴹ = refl ; [id]tᴹ = λ e → refl
  ; [∘]tᴹ = (λ where refl refl e → refl)
  }
open Substitutions substitutions
open Fragment.Model.Contexts sorts substitutions

record Extended {Γ : Con} (Γᴹ : Worlds Γ) {A : Ty Γ i} (Aᴹ : Shapes Γᴹ i A) (γ : Sub Ω (Γ ▷ A)) : Setω where
  constructor extended
  field
    older : World Γᴹ (p ∘ γ)
    newest-value : Values (at Aᴹ (p ∘ γ) older) (q refl [ γ ] refl)
open Extended

record Placed {Γ : Con} (Γᴹ : Worlds Γ) (γ : Sub Ω (Γ ▷I)) : Setω where
  constructor placed
  field
    before : World Γᴹ (pI ∘ γ)
    newest-place : End (qI [ γ ]I)
open Placed

record Nothing-more : Setω where
  constructor nothing-more

contexts : Contexts
contexts = record
  { ◇ᴹ = worlds (λ _ → Nothing-more) (λ _ → nothing-more) ; εᴹ = change λ _ _ → nothing-more ; ε∘ᴹ = refl ; ◇ηᴹ = onto-empty ◇η
  ; _▷ᴹ_ = λ Γᴹ Aᴹ → with-type Γᴹ Aᴹ ; pᴹ = change λ γ → older ; qᴹ = λ e → value λ γ x → carried e γ x (q-written (fstω e) γ) (newest-value x)
  ; _,ᴹ_[_] = λ {Aᴹ = Aᴹ} σᴹ tᴹ e → with-value Aᴹ σᴹ tᴹ e
  ; ,∘ᴹ = (λ where refl a → refl)
  ; p∘ᴹ = λ e → refl ; q[]ᴹ = (λ where refl refl b c → refl) ; pqᴹ = (λ where refl b → refl) ; pq∘ᴹ = (λ where refl refl c → refl)
  ; _▷Iᴹ = λ Γᴹ → worlds (Placed Γᴹ) (λ γ → placed (some-world Γᴹ (pI ∘ γ)) between) ; pIᴹ = change λ γ → before ; qIᴹ = ends λ γ → newest-place ; _,Iᴹ_ = λ σᴹ rᴹ → change λ γ x → placed (go σᴹ γ x) (end rᴹ γ x)
  ; startᴹ = ends λ _ _ → at-start refl ; finishᴹ = ends λ _ _ → at-finish refl
  ; ,I∘ᴹ = refl ; pI∘ᴹ = refl ; qI[]ᴹ = refl ; pqIᴹ = refl ; pqI∘ᴹ = refl ; start[]ᴹ = refl ; finish[]ᴹ = refl
  }
  where
  with-type : (Γᴹ : Worlds Γ) {A : Ty Γ i} → Shapes Γᴹ i A → Worlds (Γ ▷ A)
  with-type Γᴹ Aᴹ = worlds (Extended Γᴹ Aᴹ) (λ γ → extended (some-world Γᴹ (p ∘ γ)) (some (at Aᴹ (p ∘ γ) (some-world Γᴹ (p ∘ γ))) (q refl [ γ ] refl)))
  with-value : {Γᴹ : Worlds Γ} {Δᴹ : Worlds Δ} {σ : Sub Δ Γ} {A : Ty Γ i} (Aᴹ : Shapes Γᴹ i A) {X : Ty Δ i} {Xᴹ : Shapes Δᴹ i X} {t : Tm Δ X} (σᴹ : Change Δᴹ Γᴹ σ) →
    Value Δᴹ Xᴹ t → (e : Xᴹ is Aᴹ [ σᴹ ]Tᴹ) → Change Δᴹ (with-type Γᴹ Aᴹ) (σ , t [ fstω e ])
  with-value {σ = σ} {A} Aᴹ {t = t} σᴹ tᴹ e = change λ γ x → extended (go σᴹ γ x) (carried {Bᴹ = Aᴹ [ σᴹ ]Tᴹ} (symω e) γ x (newest-written {A = A} {σ = σ} {t} (fstω e) γ) (of tᴹ γ x))
  onto-empty : {Γᴹ : Worlds Γ} {σ : Sub Γ ◇} {σᴹ : Change Γᴹ (worlds (λ _ → Nothing-more) (λ _ → nothing-more)) σ} → σ ≡ ε → _≡ω_ {A = Σω (Sub Γ ◇) (Change Γᴹ (worlds (λ _ → Nothing-more) (λ _ → nothing-more)))} (σ , σᴹ) (ε , change λ _ _ → nothing-more)
  onto-empty refl = refl
open Contexts contexts
open Fragment.Model.Places sorts substitutions contexts

-- The ends of the interval and what lies between them have the operations of places too.
data Kind : Set where
  low high middle : Kind

kind : {r : Int Ω} → End r → Kind
kind (at-start _) = low
kind (at-finish _) = high
kind between = middle

same-end : {r : Int Ω} (a b : End r) → kind a ≡ kind b → a ≡ b
same-end (at-start _) (at-start _) e = refl
same-end (at-finish _) (at-finish _) e = refl
same-end between between e = refl

turned : Kind → Kind
turned low = high
turned high = low
turned middle = middle

higher lower-one : Kind → Kind → Kind
higher low k = k
higher high k = high
higher middle high = high
higher middle _ = middle
lower-one low k = low
lower-one high k = k
lower-one middle low = low
lower-one middle _ = middle

renamed : {r s : Int Ω} → r ≡ s → End s → End r
renamed h (at-start e) = at-start (trans h e)
renamed h (at-finish e) = at-finish (trans h e)
renamed h between = between

kind-renamed : {r s : Int Ω} (h : r ≡ s) (a : End s) → kind (renamed h a) ≡ kind a
kind-renamed h (at-start e) = refl
kind-renamed h (at-finish e) = refl
kind-renamed h between = refl

opposite-end : {r : Int Ω} → End r → End (opposite r)
opposite-end (at-start e) = at-finish (cong opposite e)
opposite-end (at-finish e) = at-start (cong opposite e)
opposite-end between = between

joined : {r s : Int Ω} → End r → End s → End (r ∪ s)
met-end : {r s : Int Ω} → End r → End s → End (r ∩ s)
joined {s = s} (at-start e) b = renamed (cong (_∪ s) e) b
joined {s = s} (at-finish e) b = at-finish (cong (_∪ s) e)
joined {r} between (at-finish e) = at-finish (cong (r ∪_) e)
joined between (at-start e) = between
joined between between = between
met-end {s = s} (at-start e) b = at-start (cong (_∩ s) e)
met-end {s = s} (at-finish e) b = renamed (cong (_∩ s) e) b
met-end {r} between (at-start e) = at-start (cong (r ∩_) e)
met-end between (at-finish e) = between
met-end between between = between

kind-opposite : {r : Int Ω} (a : End r) → kind (opposite-end a) ≡ turned (kind a)
kind-opposite (at-start _) = refl
kind-opposite (at-finish _) = refl
kind-opposite between = refl

kind-joined : {r s : Int Ω} (a : End r) (b : End s) → kind (joined a b) ≡ higher (kind a) (kind b)
kind-joined {s = s} (at-start e) b = kind-renamed (cong (_∪ s) e) b
kind-joined (at-finish e) b = refl
kind-joined between (at-start _) = refl
kind-joined between (at-finish _) = refl
kind-joined between between = refl

kind-met : {r s : Int Ω} (a : End r) (b : End s) → kind (met-end a b) ≡ lower-one (kind a) (kind b)
kind-met (at-start e) b = refl
kind-met {s = s} (at-finish e) b = kind-renamed (cong (_∩ s) e) b
kind-met between (at-start _) = refl
kind-met between (at-finish _) = refl
kind-met between between = refl

-- Places are the same if they are equal and are known to be the same ends.
same-places : {Γᴹ : Worlds Γ} {r s : Int Γ} {rᴹ : Ends Γᴹ r} {sᴹ : Ends Γᴹ s} → r ≡ s → (∀ γ x → kind (end rᴹ γ x) ≡ kind (end sᴹ γ x)) → rᴹ is-place sᴹ
same-places {Γ = Γ} {Γᴹ = Γᴹ} {r} {rᴹ = rᴹ} {sᴹ} refl h = congω (λ f → _,_ {A = Int Γ} {B = Ends Γᴹ} r (ends f)) (pointwise-ω λ γ → pointwiseω λ x → same-end _ _ (h γ x))

turned-twice : ∀ k → turned (turned k) ≡ k
turned-twice low = refl
turned-twice high = refl
turned-twice middle = refl

turned-higher : ∀ k l → turned (higher k l) ≡ lower-one (turned k) (turned l)
turned-higher low l = refl
turned-higher high l = refl
turned-higher middle low = refl
turned-higher middle high = refl
turned-higher middle middle = refl

turned-lower : ∀ k l → turned (lower-one k l) ≡ higher (turned k) (turned l)
turned-lower low l = refl
turned-lower high l = refl
turned-lower middle low = refl
turned-lower middle high = refl
turned-lower middle middle = refl

higher-low : ∀ k → higher k low ≡ k
higher-low low = refl
higher-low high = refl
higher-low middle = refl

higher-high : ∀ k → higher k high ≡ high
higher-high low = refl
higher-high high = refl
higher-high middle = refl

lower-low : ∀ k → lower-one k low ≡ low
lower-low low = refl
lower-low high = refl
lower-low middle = refl

lower-high : ∀ k → lower-one k high ≡ k
lower-high low = refl
lower-high high = refl
lower-high middle = refl

higher-swap : ∀ k l → higher k l ≡ higher l k
higher-swap low l = sym (higher-low l)
higher-swap high l = sym (higher-high l)
higher-swap middle low = refl
higher-swap middle high = refl
higher-swap middle middle = refl

higher-regroup : ∀ k l m → higher (higher k l) m ≡ higher k (higher l m)
higher-regroup low l m = refl
higher-regroup high l m = refl
higher-regroup middle low m = refl
higher-regroup middle high m = refl
higher-regroup middle middle low = refl
higher-regroup middle middle high = refl
higher-regroup middle middle middle = refl

higher-absorbs : ∀ k l → higher k (lower-one k l) ≡ k
higher-absorbs low l = refl
higher-absorbs high l = refl
higher-absorbs middle low = refl
higher-absorbs middle high = refl
higher-absorbs middle middle = refl

lower-over-higher : ∀ k l m → lower-one k (higher l m) ≡ higher (lower-one k l) (lower-one k m)
lower-over-higher low l m = refl
lower-over-higher high l m = refl
lower-over-higher middle low m = refl
lower-over-higher middle high low = refl
lower-over-higher middle high high = refl
lower-over-higher middle high middle = refl
lower-over-higher middle middle low = refl
lower-over-higher middle middle high = refl
lower-over-higher middle middle middle = refl

both-kinds : {k k' l l' : Kind} (f : Kind → Kind → Kind) → k ≡ k' → l ≡ l' → f k l ≡ f k' l'
both-kinds f refl refl = refl

places : Places
places = record
  { oppositeᴹ = λ rᴹ → ends λ γ x → opposite-end (end rᴹ γ x) ; _∪ᴹ_ = λ rᴹ sᴹ → ends λ γ x → joined (end rᴹ γ x) (end sᴹ γ x) ; _∩ᴹ_ = λ rᴹ sᴹ → ends λ γ x → met-end (end rᴹ γ x) (end sᴹ γ x)
  ; opposite[]ᴹ = refl ; ∪[]ᴹ = refl ; ∩[]ᴹ = refl ; opposite-startᴹ = refl ; opposite-finishᴹ = refl
  ; opposite-oppositeᴹ = λ {rᴹ = rᴹ} → same-places refl λ γ x → by-twice (end rᴹ γ x)
  ; opposite-∪ᴹ = λ {rᴹ = rᴹ} {sᴹ = sᴹ} → same-places refl λ γ x → by-∪ (end rᴹ γ x) (end sᴹ γ x)
  ; opposite-∩ᴹ = λ {rᴹ = rᴹ} {sᴹ = sᴹ} → same-places refl λ γ x → by-∩ (end rᴹ γ x) (end sᴹ γ x)
  ; start-∪ᴹ = λ {rᴹ = rᴹ} → same-places refl λ γ x → kind-renamed refl (end rᴹ γ x)
  ; ∪-startᴹ = λ {rᴹ = rᴹ} → same-places refl λ γ x → trans (kind-joined (end rᴹ γ x) (at-start refl)) (higher-low _)
  ; finish-∪ᴹ = same-places refl λ γ x → refl
  ; ∪-finishᴹ = λ {rᴹ = rᴹ} → same-places refl λ γ x → trans (kind-joined (end rᴹ γ x) (at-finish refl)) (higher-high (kind (end rᴹ γ x)))
  ; start-∩ᴹ = same-places refl λ γ x → refl
  ; ∩-startᴹ = λ {rᴹ = rᴹ} → same-places refl λ γ x → trans (kind-met (end rᴹ γ x) (at-start refl)) (lower-low (kind (end rᴹ γ x)))
  ; finish-∩ᴹ = λ {rᴹ = rᴹ} → same-places refl λ γ x → kind-renamed refl (end rᴹ γ x)
  ; ∩-finishᴹ = λ {rᴹ = rᴹ} → same-places refl λ γ x → trans (kind-met (end rᴹ γ x) (at-finish refl)) (lower-high _)
  ; ∪-swapᴹ = λ {r = r} {s = s} rᴹ sᴹ → same-places (∪-swap r s) λ γ x → by-swap (end rᴹ γ x) (end sᴹ γ x)
  ; ∪-regroupᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → same-places (∪-regroup r s t) λ γ x → by-regroup (end rᴹ γ x) (end sᴹ γ x) (end tᴹ γ x)
  ; ∪-absorbsᴹ = λ {r = r} {s = s} rᴹ sᴹ → same-places (∪-absorbs r s) λ γ x → by-absorbs (end rᴹ γ x) (end sᴹ γ x)
  ; ∩-over-∪ᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → same-places (∩-over-∪ r s t) λ γ x → by-over (end rᴹ γ x) (end sᴹ γ x) (end tᴹ γ x)
  }
  where
  by-twice : {r : Int Ω} (a : End r) → kind (opposite-end (opposite-end a)) ≡ kind a
  by-twice a = trans (kind-opposite (opposite-end a)) (trans (cong turned (kind-opposite a)) (turned-twice (kind a)))
  by-∪ : {r s : Int Ω} (a : End r) (b : End s) → kind (opposite-end (joined a b)) ≡ kind (met-end (opposite-end a) (opposite-end b))
  by-∪ a b = trans (kind-opposite (joined a b)) (trans (cong turned (kind-joined a b)) (trans (turned-higher (kind a) (kind b))
    (sym (trans (kind-met (opposite-end a) (opposite-end b)) (both-kinds lower-one (kind-opposite a) (kind-opposite b))))))
  by-∩ : {r s : Int Ω} (a : End r) (b : End s) → kind (opposite-end (met-end a b)) ≡ kind (joined (opposite-end a) (opposite-end b))
  by-∩ a b = trans (kind-opposite (met-end a b)) (trans (cong turned (kind-met a b)) (trans (turned-lower (kind a) (kind b))
    (sym (trans (kind-joined (opposite-end a) (opposite-end b)) (both-kinds higher (kind-opposite a) (kind-opposite b))))))
  by-swap : {r s : Int Ω} (a : End r) (b : End s) → kind (joined a b) ≡ kind (joined b a)
  by-swap a b = trans (kind-joined a b) (trans (higher-swap (kind a) (kind b)) (sym (kind-joined b a)))
  by-regroup : {r s t : Int Ω} (a : End r) (b : End s) (c : End t) → kind (joined (joined a b) c) ≡ kind (joined a (joined b c))
  by-regroup a b c = trans (kind-joined (joined a b) c) (trans (both-kinds higher (kind-joined a b) refl) (trans (higher-regroup (kind a) (kind b) (kind c))
    (sym (trans (kind-joined a (joined b c)) (both-kinds higher refl (kind-joined b c))))))
  by-absorbs : {r s : Int Ω} (a : End r) (b : End s) → kind (joined a (met-end a b)) ≡ kind a
  by-absorbs a b = trans (kind-joined a (met-end a b)) (trans (both-kinds higher refl (kind-met a b)) (higher-absorbs (kind a) (kind b)))
  by-over : {r s t : Int Ω} (a : End r) (b : End s) (c : End t) → kind (met-end a (joined b c)) ≡ kind (joined (met-end a b) (met-end a c))
  by-over a b c = trans (kind-met a (joined b c)) (trans (both-kinds lower-one refl (kind-joined b c)) (trans (lower-over-higher (kind a) (kind b) (kind c))
    (sym (trans (kind-joined (met-end a b) (met-end a c)) (both-kinds higher (kind-met a b) (kind-met a c))))))
open Places places

record Two {a b : Level} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor two
  field
    one-of : A
    other-of : B one-of

