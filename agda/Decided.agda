module Decided where

open import Equality
open import Syntax
open import Model
open import Model.Sorts
open import Induction
open import Cubes.Cube
open import Covered using (Covered; covered-plain; covered-opposite; covered-∪; covered-∩; plain-start; plain-finish; Simple; simple-rest; simple-last; simple-id; two-first)
import Model.Substitutions
import Model.Contexts
import Model.Places
import Model.Faces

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

no-yes : no ≡ yes → ⊥ᵖ
no-yes ()

-- What is known about a place: whether it is certainly the finish, whether it is certainly the start,
-- and that numbers on its face are determined by their values over cubes
record Known {Ψ : Cube} (r : Int (cube Ψ)) : Set where
  constructor known
  field
    at-finish at-start : Bool
    is-finish : at-finish ≡ yes → r ≡ finish
    is-start : at-start ≡ yes → r ≡ start
    apart : at-finish ≡ yes → at-start ≡ yes → ⊥ᵖ
    covered : Covered Ψ r
open Known

known-equal : {Ψ : Cube} {r : Int (cube Ψ)} (k l : Known {Ψ} r) → at-finish k ≡ at-finish l → at-start k ≡ at-start l → k ≡ l
known-equal (known a b _ _ _ _) (known .a .b _ _ _ _) refl refl = refl

record One : Setω where
  constructor one

record Conᵈ (Γ : Con) : Setω₁ where
  constructor con
  field on : ∀ Ψ → Sub (cube Ψ) Γ → Setω
open Conᵈ

record Subᵈ (Δᴹ : Conᵈ Δ) (Γᴹ : Conᵈ Γ) (σ : Sub Δ Γ) : Setω where
  constructor sub
  field to : ∀ Ψ γ → on Δᴹ Ψ γ → on Γᴹ Ψ (σ ∘ γ)
open Subᵈ

record Intᵈ (Γᴹ : Conᵈ Γ) (r : Int Γ) : Setω where
  constructor int
  field about : ∀ Ψ γ → on Γᴹ Ψ γ → Known {Ψ} (r [ γ ]I)
open Intᵈ

sorts : Sorts
sorts = record { Conᴹ = Conᵈ ; Subᴹ = Subᵈ ; Tyᴹ = λ _ _ _ → One ; Tmᴹ = λ _ _ _ → One ; Intᴹ = Intᵈ }

open Sorts sorts
open Model.Substitutions sorts

substitutions : Substitutions
substitutions = record
  { idᴹ = sub (λ Ψ γ x → x)
  ; _∘ᴹ_ = λ {δ = δ} σᴹ δᴹ → sub (λ Ψ γ x → to σᴹ Ψ (δ ∘ γ) (to δᴹ Ψ γ x))
  ; _[_]Tᴹ = λ _ _ → one
  ; _[_]ᴹ_ = λ _ _ _ → one
  ; _[_]Iᴹ = λ {σ = σ} rᴹ σᴹ → int (λ Ψ γ x → about rᴹ Ψ (σ ∘ γ) (to σᴹ Ψ γ x))
  ; assᴹ = refl ; idlᴹ = refl ; idrᴹ = refl ; [id]Tᴹ = refl ; [∘]Tᴹ = refl ; [id]Iᴹ = refl ; [∘]Iᴹ = refl
  ; [id]tᴹ = λ _ → refl
  ; [∘]tᴹ = λ _ _ _ → refl
  }
open Substitutions substitutions
open Model.Contexts sorts substitutions

record WithPlace (Γᴹ : Conᵈ Γ) (Ψ : Cube) (γ : Sub (cube Ψ) (Γ ▷I)) : Setω where
  constructor _,_
  field
    before : on Γᴹ Ψ (pI ∘ γ)
    last : Known {Ψ} (qI [ γ ]I)
open WithPlace

start-known : {Ψ : Cube} → Known {Ψ} start
start-known = known no yes (λ ()) (λ _ → refl) (λ ()) (covered-plain plain-start)

finish-known : {Ψ : Cube} → Known {Ψ} finish
finish-known = known yes no (λ _ → refl) (λ ()) (λ _ ()) (covered-plain plain-finish)

onto-empty : {Γᴹ : Conᵈ Γ} {σ : Sub Γ ◇} {σᴹ : Subᵈ Γᴹ (con (λ _ _ → One)) σ} → σ ≡ ε →
  _≡ω_ {A = Σω (Sub Γ ◇) (Subᵈ Γᴹ (con (λ _ _ → One)))} (σ , σᴹ) (ε , sub (λ _ _ _ → one))
onto-empty refl = refl

contexts : Contexts
contexts = record
  { ◇ᴹ = con (λ _ _ → One) ; εᴹ = sub (λ _ _ _ → one) ; ε∘ᴹ = refl ; ◇ηᴹ = onto-empty ◇η
  ; _▷ᴹ_ = λ Γᴹ _ → con (λ Ψ γ → on Γᴹ Ψ (p ∘ γ))
  ; pᴹ = sub (λ _ _ x → x) ; qᴹ = λ _ → one ; _,ᴹ_[_] = λ σᴹ _ _ → sub (to σᴹ)
  ; ,∘ᴹ = λ _ _ → refl ; p∘ᴹ = λ _ → refl ; q[]ᴹ = λ _ _ _ _ → refl ; pqᴹ = λ _ _ → refl ; pq∘ᴹ = λ _ _ _ → refl
  ; _▷Iᴹ = λ Γᴹ → con (WithPlace Γᴹ)
  ; pIᴹ = sub (λ _ _ → before) ; qIᴹ = int (λ _ _ → last)
  ; _,Iᴹ_ = λ σᴹ rᴹ → sub (λ Ψ γ x → to σᴹ Ψ γ x , about rᴹ Ψ γ x)
  ; startᴹ = int (λ _ _ _ → start-known) ; finishᴹ = int (λ _ _ _ → finish-known)
  ; ,I∘ᴹ = refl ; pI∘ᴹ = refl ; qI[]ᴹ = refl ; pqIᴹ = refl ; pqI∘ᴹ = refl ; start[]ᴹ = refl ; finish[]ᴹ = refl
  }
open Contexts contexts
open Model.Places sorts substitutions contexts

-- Two places are the same if they are equal and the same is known about them.
same-place : {Γᴹ : Conᵈ Γ} {r s : Int Γ} {rᴹ : Intᵈ Γᴹ r} {sᴹ : Intᵈ Γᴹ s} → r ≡ s →
  (∀ Ψ γ x → at-finish (about rᴹ Ψ γ x) ≡ at-finish (about sᴹ Ψ γ x)) → (∀ Ψ γ x → at-start (about rᴹ Ψ γ x) ≡ at-start (about sᴹ Ψ γ x)) → rᴹ is-place sᴹ
same-place {Γ = Γ} {Γᴹ = Γᴹ} {r} {rᴹ = rᴹ} {sᴹ} refl f g = build (pointwise-ω λ Ψ → pointwise-ω λ γ → pointwiseω λ x → known-equal _ _ (f Ψ γ x) (g Ψ γ x))
  where
  build : {a b : ∀ Ψ γ → on Γᴹ Ψ γ → Known {Ψ} (r [ γ ]I)} → a ≡ω b → _≡ω_ {A = Σω (Int Γ) (Intᵈ Γᴹ)} (r , int a) (r , int b)
  build refl = refl

module _ {Ψ : Cube} where
  opposite-known : {r : Int (cube Ψ)} → Known {Ψ} r → Known {Ψ} (opposite r)
  opposite-known {r} k = known (at-start k) (at-finish k) (λ e → cong opposite (is-start k e)) (λ e → cong opposite (is-finish k e)) (λ a b → apart k b a) (covered-opposite {r = r} (covered k))

  either : {a b : Bool} {P : Prop} → (a ≡ yes → P) → (b ≡ yes → P) → a or b ≡ yes → P
  either {yes} f g e = f refl
  either {no} f g e = g e

  both : {a b : Bool} {P : Prop} → (a ≡ yes → b ≡ yes → P) → a and b ≡ yes → P
  both {yes} f e = f refl e

  union-known : {r s : Int (cube Ψ)} → Known {Ψ} r → Known {Ψ} s → Known {Ψ} (r ∪ s)
  union-known {r} {s} k l = known (at-finish k or at-finish l) (at-start k and at-start l)
    (either (λ e → cong (_∪ s) (is-finish k e)) (λ e → cong (r ∪_) (is-finish l e)))
    (both λ a b → trans (cong (_∪ s) (is-start k a)) (is-start l b))
    (λ a → both λ b c → either (λ a → apart k a b) (λ a → apart l a c) a)
    (covered-∪ {r = r} {s} (covered k) (covered l))

  meet-known : {r s : Int (cube Ψ)} → Known {Ψ} r → Known {Ψ} s → Known {Ψ} (r ∩ s)
  meet-known {r} {s} k l = known (at-finish k and at-finish l) (at-start k or at-start l)
    (both λ a b → trans (cong (_∩ s) (is-finish k a)) (is-finish l b))
    (either (λ e → cong (_∩ s) (is-start k e)) (λ e → cong (r ∩_) (is-start l e)))
    (λ a b → both (λ c d → either (λ b → apart k c b) (λ b → apart l d b) b) a)
    (covered-∩ {r = r} {s} (covered k) (covered l))

or-no : ∀ a → a or no ≡ a
or-no yes = refl
or-no no = refl
or-yes : ∀ a → a or yes ≡ yes
or-yes yes = refl
or-yes no = refl
and-no : ∀ a → a and no ≡ no
and-no yes = refl
and-no no = refl
and-yes : ∀ a → a and yes ≡ a
and-yes yes = refl
and-yes no = refl
or-swap : ∀ a b → a or b ≡ b or a
or-swap yes b = sym (or-yes b)
or-swap no b = sym (or-no b)
and-swap : ∀ a b → a and b ≡ b and a
and-swap yes b = sym (and-yes b)
and-swap no b = sym (and-no b)
or-regroup : ∀ a b c → (a or b) or c ≡ a or (b or c)
or-regroup yes b c = refl
or-regroup no b c = refl
and-regroup : ∀ a b c → (a and b) and c ≡ a and (b and c)
and-regroup yes b c = refl
and-regroup no b c = refl
or-absorbs : ∀ a b → a or (a and b) ≡ a
or-absorbs yes b = refl
or-absorbs no b = refl
and-absorbs : ∀ a b → a and (a or b) ≡ a
and-absorbs yes b = refl
and-absorbs no b = refl
and-over-or : ∀ a b c → a and (b or c) ≡ (a and b) or (a and c)
and-over-or yes b c = refl
and-over-or no b c = refl
or-over-and : ∀ a b c → a or (b and c) ≡ (a or b) and (a or c)
or-over-and yes b c = refl
or-over-and no b c = refl

places : Places
places = record
  { oppositeᴹ = λ rᴹ → int (λ Ψ γ x → opposite-known {Ψ} (about rᴹ Ψ γ x))
  ; _∪ᴹ_ = λ rᴹ sᴹ → int (λ Ψ γ x → union-known {Ψ} (about rᴹ Ψ γ x) (about sᴹ Ψ γ x))
  ; _∩ᴹ_ = λ rᴹ sᴹ → int (λ Ψ γ x → meet-known {Ψ} (about rᴹ Ψ γ x) (about sᴹ Ψ γ x))
  ; opposite[]ᴹ = refl ; ∪[]ᴹ = refl ; ∩[]ᴹ = refl ; opposite-startᴹ = refl ; opposite-finishᴹ = refl
  ; opposite-oppositeᴹ = refl ; opposite-∪ᴹ = refl ; opposite-∩ᴹ = refl
  ; start-∪ᴹ = refl
  ; ∪-startᴹ = same-place refl (λ _ _ _ → or-no _) (λ _ _ _ → and-yes _)
  ; finish-∪ᴹ = refl
  ; ∪-finishᴹ = same-place refl (λ _ _ _ → or-yes _) (λ _ _ _ → and-no _)
  ; start-∩ᴹ = refl
  ; ∩-startᴹ = same-place refl (λ _ _ _ → and-no _) (λ _ _ _ → or-yes _)
  ; finish-∩ᴹ = refl
  ; ∩-finishᴹ = same-place refl (λ _ _ _ → and-yes _) (λ _ _ _ → or-no _)
  ; ∪-swapᴹ = λ {r = r} {s = s} rᴹ sᴹ → same-place (∪-swap r s) (λ Ψ γ x → or-swap (at-finish (about rᴹ Ψ γ x)) _) (λ Ψ γ x → and-swap (at-start (about rᴹ Ψ γ x)) _)
  ; ∪-regroupᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → same-place (∪-regroup r s t) (λ Ψ γ x → or-regroup (at-finish (about rᴹ Ψ γ x)) _ _) (λ Ψ γ x → and-regroup (at-start (about rᴹ Ψ γ x)) _ _)
  ; ∪-absorbsᴹ = λ {r = r} {s = s} rᴹ sᴹ → same-place (∪-absorbs r s) (λ Ψ γ x → or-absorbs (at-finish (about rᴹ Ψ γ x)) _) (λ Ψ γ x → and-absorbs (at-start (about rᴹ Ψ γ x)) _)
  ; ∩-over-∪ᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → same-place (∩-over-∪ r s t) (λ Ψ γ x → and-over-or (at-finish (about rᴹ Ψ γ x)) _ _) (λ Ψ γ x → or-over-and (at-start (about rᴹ Ψ γ x)) _ _)
  }
open Places places
open Model.Faces sorts substitutions contexts places

record OnFace (Γᴹ : Conᵈ Γ) {r : Int Γ} (rᴹ : Intᵈ Γᴹ r) (Ψ : Cube) (γ : Sub (cube Ψ) (Γ ▷F r)) : Setω where
  constructor _,_
  field
    before : on Γᴹ Ψ (pF ∘ γ)
    reached : at-finish (about rᴹ Ψ (pF ∘ γ) before) ≡ yes
open OnFace

then-no : {a b : Bool} → (a ≡ yes → b ≡ yes → ⊥ᵖ) → a ≡ yes → b ≡ no
then-no {b = no} f e = refl
then-no {b = yes} f e with f e refl
... | ()

finish-at : {Γᴹ : Conᵈ Γ} {r : Int Γ} {rᴹ : Intᵈ Γᴹ r} → rᴹ is-place finishᴹ → ∀ Ψ γ x → at-finish (about rᴹ Ψ γ x) ≡ yes
finish-at refl Ψ γ x = refl

one-term : {A : Ty Γ i} {t u : Tm Γ A} → t ≡ u → _≡ω_ {A = Σω (Tm Γ A) (λ _ → One)} (t , one) (u , one)
one-term refl = refl

faces : Faces
faces = record
  { _▷Fᴹ_ = λ Γᴹ rᴹ → con (OnFace Γᴹ rᴹ)
  ; pFᴹ = sub (λ _ _ → before)
  ; on-faceᴹ = λ {rᴹ = rᴹ} → same-place on-face (λ _ _ → reached) (λ Ψ γ x → then-no (apart (about rᴹ Ψ (pF ∘ γ) (before x))) (reached x))
  ; _,Fᴹ_ = λ {rᴹ = rᴹ} σᴹ e → sub (λ Ψ γ x → to σᴹ Ψ γ x , finish-at e Ψ γ x)
  ; ,F∘ᴹ = λ _ _ → refl ; pF∘ᴹ = λ _ → refl ; pqFᴹ = λ _ → refl ; pqF∘ᴹ = λ _ → refl
  ; splitᴹ = λ _ _ _ _ _ _ _ _ → one
  ; split[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl
  ; split-firstᴹ = λ {A = A} {r = r} {s} {t} {u} h _ _ _ _ _ a e f _ → one-term (split-first {A = A} {r = r} {s} {fstω h} {t} {u} {fstω a} {fstω e} (fstω f))
  ; split-secondᴹ = λ {A = A} {r = r} {s} {t} {u} h _ _ _ _ _ a e f _ → one-term (split-second {A = A} {r = r} {s} {fstω h} {t} {u} {fstω a} {fstω e} (fstω f))
  ; split-sameᴹ = λ {r = r} {s} {t} h _ _ _ _ _ → one-term (split-same {r = r} {s} (fstω h) t)
  ; absurdᴹ = λ _ _ → one
  ; absurd-anyᴹ = λ {t = t} e _ → one-term (absurd-any (fstω e) t)
  }

nothing-else : Model
nothing-else = record
  { sorts = sorts ; substitutions = substitutions ; contexts = contexts ; places = places ; faces = faces
  ; functions = record
    { Πᴹ = λ _ _ → one ; lamᴹ = λ _ _ → one ; appᴹ = λ _ _ _ _ _ → one ; Π[]ᴹ = λ _ → refl ; lam[]ᴹ = λ _ _ _ _ → refl
    ; app[]ᴹ = λ _ _ _ _ _ _ _ _ → refl ; Πβᴹ = λ _ _ _ _ → refl ; Πηᴹ = λ _ _ _ _ → one-term Πη }
  ; pairs = record
    { Σᴹ = λ _ _ → one ; pairᴹ = λ _ _ _ _ → one ; part₁ᴹ = λ _ _ _ → one ; part₂ᴹ = λ _ _ _ _ → one ; Σ[]ᴹ = λ _ → refl ; pair[]ᴹ = λ _ _ _ _ _ _ _ → refl
    ; part₁[]ᴹ = λ _ _ _ _ _ _ → refl ; part₂[]ᴹ = λ _ _ _ _ _ _ _ _ → refl ; part₁-pairᴹ = λ _ _ _ _ _ → refl ; part₂-pairᴹ = λ _ _ _ _ _ _ → refl
    ; pair-partsᴹ = λ {t = t} _ → one-term (pair-parts {t = t}) }
  ; sums = record
    { Sumᴹ = λ _ _ → one ; inlᴹ = λ _ _ → one ; inrᴹ = λ _ _ → one ; Sum[]ᴹ = refl ; inl[]ᴹ = λ _ _ _ → refl ; inr[]ᴹ = λ _ _ _ → refl
    ; casesᴹ = λ _ _ _ _ _ _ _ _ → one ; cases[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl ; cases-inlᴹ = λ _ _ _ _ _ _ _ → refl ; cases-inrᴹ = λ _ _ _ _ _ _ _ → refl }
  ; small = record
    { Emptyᴹ = one ; Empty[]ᴹ = refl ; no-caseᴹ = λ _ _ _ _ → one ; no-case[]ᴹ = λ _ _ _ _ _ _ _ _ → refl
    ; Unitᴹ = one ; Unit[]ᴹ = refl ; unitᴹ = λ _ → one ; unit[]ᴹ = λ _ _ _ → refl ; one-caseᴹ = λ _ _ _ _ _ → one ; one-case[]ᴹ = λ _ _ _ _ _ _ _ _ _ → refl ; one-case-unitᴹ = λ _ _ _ _ → refl }
  ; paths = record
    { operations = record { Pathᴹ = λ _ _ _ → one ; alongᴹ = λ _ _ _ _ → one ; pointᴹ = λ _ _ _ _ → one }
    ; laws = record
      { Path[]ᴹ = λ _ _ → refl ; along[]ᴹ = λ _ _ _ _ _ _ _ _ _ → refl ; point[]ᴹ = λ _ _ _ _ _ _ _ → refl
      ; Pathβᴹ = λ _ _ _ _ _ → refl ; point-startᴹ = λ _ _ _ → refl ; point-finishᴹ = λ _ _ _ → refl }
    ; extensionality = record { Pathηᴹ = λ _ _ _ _ _ _ → one-term Pathη } }
  ; numbers = record
    { ℕᴹ = one ; zeᴹ = λ _ → one ; suᴹ = λ _ _ → one ; ℕ[]ᴹ = refl ; ze[]ᴹ = λ _ _ _ → refl ; su[]ᴹ = λ _ _ _ _ → refl
    ; recᴹ = λ _ _ _ _ _ _ _ _ _ → one ; reczeᴹ = λ _ _ _ _ _ _ _ → refl ; recsuᴹ = λ _ _ _ _ _ _ _ → refl
    ; rec[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl }
  ; compositions = record
    { hcompᴹ = λ _ _ _ _ _ _ _ _ → one ; hcomp[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl ; hcomp-zeᴹ = λ _ _ _ _ _ _ _ _ → refl
    ; hcomp-suᴹ = λ _ _ _ _ _ _ _ _ _ _ _ → refl
    ; hcomp-reachedᴹ = λ {r = r} {s} {u} {a} c _ _ _ _ _ b e f _ _ → one-term (hcomp-reached {r = r} {s} {fstω c} {u} {a} {fstω b} {e = fstω e} (fstω f)) }
  ; universes = record
    { Uᴹ = λ _ → one ; Elᴹ = λ _ → one ; codeᴹ = λ _ _ → one ; U[]ᴹ = refl ; El[]ᴹ = λ _ → refl ; code[]ᴹ = λ _ _ _ → refl
    ; Elcodeᴹ = λ _ → refl ; codeElᴹ = λ _ _ → refl ; Upᴹ = λ _ → one ; raiseᴹ = λ _ _ → one ; lowerᴹ = λ _ _ _ → one
    ; Up[]ᴹ = refl ; raise[]ᴹ = λ _ _ _ → refl ; lower[]ᴹ = λ _ _ _ _ _ → refl ; Upβᴹ = λ _ _ _ _ → refl ; Upηᴹ = λ _ _ _ _ → refl }
  }

open Hold nothing-else using (every-con; every-int; equal-int)

-- Nothing is known about the places of a cube.
unknown : ∀ Ψ {Φ} {γ : Φ ⇒ Ψ} → Simple Φ Ψ γ → on (every-con (cube Ψ)) Φ γ
unknown ∙ g = one
unknown (Ψ +) g = unknown Ψ (simple-rest g) , known no no (λ ()) (λ ()) (λ ()) (covered-plain (simple-last g))

found : ∀ Ψ (r : Int (cube Ψ)) → Known {Ψ} r
found Ψ r = about (every-int r) Ψ id (unknown Ψ (simple-id Ψ))

found-finish : ∀ Ψ {r : Int (cube Ψ)} → r ≡ finish → at-finish (found Ψ r) ≡ yes
found-finish Ψ e = finish-at (equal-int e) Ψ id (unknown Ψ (simple-id Ψ))

data Which (r s : Int Γ) : Set where
  by-first : r ≡ finish → Which r s
  by-second : s ≡ finish → Which r s

-- If two faces cover a cube, one of them is the whole cube.
which : ∀ Ψ (r s : Int (cube Ψ)) → r ∪ s ≡ finish → Which r s
which Ψ r s h = pick (at-finish (found Ψ r)) (at-finish (found Ψ s)) (is-finish (found Ψ r)) (is-finish (found Ψ s)) (found-finish Ψ h)
  where
  pick : ∀ a b → (a ≡ yes → r ≡ finish) → (b ≡ yes → s ≡ finish) → a or b ≡ yes → Which r s
  pick yes b f g e = by-first (f refl)
  pick no yes f g e = by-second (g refl)

ends-apart : ∀ Ψ → start {cube Ψ} ≡ finish → ⊥ᵖ
ends-apart Ψ e = no-yes (found-finish Ψ e)

-- Numbers on a face of a cube are equal if they are equal over every cube that reaches the face.
same-on-face : ∀ Ψ (r : Int (cube Ψ)) (t u : Tm (cube Ψ ▷F r) ℕ) →
  (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → t [ γ ,F f ] refl ≡ u [ γ ,F f ] refl) → t ≡ u
same-on-face Ψ r t u h = two-first (covered (found Ψ r) Ψ id (simple-id Ψ)) finish t u λ Φ γ _ f → cong (λ v → v [ pF ] refl) (h Φ γ f)
