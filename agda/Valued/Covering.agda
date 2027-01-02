import Cubes.Decisions

module Valued.Covering (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Terms.Faces using (on-both; all-equal)
open import Syntax.Kan
open import Terms.TypesEqual
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Faces Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.KanUniverse Variables
open import Cubes.KanReached Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (tm-parts)
open Decisions decisions using (which; ends-apart)

all-of : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴷ Γᴹ i A → ∀ {Ψ} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → Whole Ψ i (A [ γ ]T)
all-of Aᴷ {Ψ} {γ} x = whole-type (here (raw Aᴷ) x) (moves Aᴷ Ψ γ x) (keeps Aᴷ Ψ γ x)

-- A type over cubes together with everything that is known about it
record Known-type (Ψ : Cube) (i : Nat) : Set (lsuc (lev i)) where
  constructor known-type
  field
    type-over : Ty (cube Ψ) i
    known-over : Whole Ψ i type-over
open Known-type

known-at : {Γᴹ : Conᴹ Γ} → Σω (Ty Γ i) (Tyᴷ Γᴹ i) → ∀ {Ψ} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → Known-type Ψ i
known-at (A , Aᴷ) {γ = γ} x = known-type (A [ γ ]T) (all-of Aᴷ x)

-- Types are equal if they are equal and everything known about them is the same.
types-equal : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) (Bᴷ : Tyᴷ Γᴹ i B) → A ≡ B → (∀ Ψ γ (x : Elem Γᴹ Ψ γ) → known-at (A , Aᴷ) x ≡ known-at (B , Bᴷ) x) → _≡ω_ {A = Σω (Ty Γ i) (Tyᴷ Γᴹ i)} (A , Aᴷ) (B , Bᴷ)
types-equal {i = i} {Γᴹ = Γᴹ} {A} Aᴷ Bᴷ refl h = on-second (transω (symω (El-code Aᴷ)) (transω (congω Elʷ (tm-equal (codeʷ Aᴷ) (codeʷ Bᴷ) λ Ψ γ x → inner (h Ψ γ x))) (El-code Bᴷ)))
  where
  on-second : {X Y : Tyᴷ Γᴹ i A} → X ≡ω Y → _≡ω_ {A = Σω (Ty _ i) (Tyᴷ Γᴹ i)} (A , X) (A , Y)
  on-second refl = refl
  inner : ∀ {Ψ} {T : Ty (cube Ψ) i} {V W : Whole Ψ i T} → known-type T V ≡ known-type T W → V ≡ W
  inner {Ψ} {T} {V} e = found e refl
    where
    found : ∀ {z} → known-type T V ≡ z → (e : type-over z ≡ T) → V ≡ carry₀ (λ T _ → Whole Ψ i T) (known-over z) e
    found refl e = refl

kan-parts : {Γ : Whole-con} {A B : Whole-kan Γ i} → A ≡ω B → _≡ω_ {A = Σω (Ty (Whole-con.syn Γ) i) (Tyᴷ (Whole-con.val Γ) i)} (_ , Whole-kan.val A) (_ , Whole-kan.val B)
kan-parts refl = refl

kan-whole : {Γ : Whole-con} {A B : Whole-kan Γ i} → _≡ω_ {A = Σω (Ty (Whole-con.syn Γ) i) (Tyᴷ (Whole-con.val Γ) i)} (_ , Whole-kan.val A) (_ , Whole-kan.val B) → A ≡ω B
kan-whole refl = refl

on-face-types : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) (Bᴷ : Tyᴷ Γᴹ i B) {r : Int Γ} →
  _≡ω_ {A = Σω (Ty (Γ ▷F r) i) (Tyᴷ (faceᶜ Γᴹ r) i)} (_ , Aᴷ [ outᶜ {r = r} ]ᴷ) (_ , Bᴷ [ outᶜ {r = r} ]ᴷ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → r [ γ ]I ≡ finish → known-at (A , Aᴷ) x ≡ known-at (B , Bᴷ) x
on-face-types {i = i} {Γᴹ = Γᴹ} Aᴷ Bᴷ {r} e Ψ γ x f = at-face e
  where
  at-face : {X Y : Σω (Ty (_ ▷F r) i) (Tyᴷ (faceᶜ Γᴹ r) i)} → X ≡ω Y → known-at X (onto x f) ≡ known-at Y (onto x f)
  at-face refl = refl

both-types : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) (Bᴷ : Tyᴷ Γᴹ i B) {r s : Int Γ} → r ∪ s ≡ finish →
  _≡ω_ {A = Σω (Ty (Γ ▷F r) i) (Tyᴷ (faceᶜ Γᴹ r) i)} (_ , Aᴷ [ outᶜ {r = r} ]ᴷ) (_ , Bᴷ [ outᶜ {r = r} ]ᴷ) →
  _≡ω_ {A = Σω (Ty (Γ ▷F s) i) (Tyᴷ (faceᶜ Γᴹ s) i)} (_ , Aᴷ [ outᶜ {r = s} ]ᴷ) (_ , Bᴷ [ outᶜ {r = s} ]ᴷ) → _≡ω_ {A = Σω (Ty Γ i) (Tyᴷ Γᴹ i)} (A , Aᴷ) (B , Bᴷ)
both-types {Γᴹ = Γᴹ} {A} {B} Aᴷ Bᴷ {r} {s} h a b = types-equal Aᴷ Bᴷ (on-types {r = r} {s} h (fstω a) (fstω b)) λ Ψ γ x → either Ψ γ x (which Ψ (r [ γ ]I) (s [ γ ]I) (cong (_[ γ ]I) h))
  where
  either : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Which (r [ γ ]I) (s [ γ ]I) → known-at (A , Aᴷ) x ≡ known-at (B , Bᴷ) x
  either Ψ γ x (by-first f) = on-face-types Aᴷ Bᴷ {r} a Ψ γ x f
  either Ψ γ x (by-second f) = on-face-types Aᴷ Bᴷ {s} b Ψ γ x f

both-terms : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {t u : Tm Γ A} (tᴹ : Tmᴹ Γᴹ Aᴹ t) (uᴹ : Tmᴹ Γᴹ Aᴹ u) {r s : Int Γ} → r ∪ s ≡ finish →
  _≡ω_ {A = Σω (Tm (Γ ▷F r) (A [ pF ]T)) (Tmᴹ (faceᶜ Γᴹ r) (Aᴹ [ outᶜ {r = r} ]ᶜ))} (_ , pulled {Aᴹ = Aᴹ} tᴹ (outᶜ {r = r})) (_ , pulled {Aᴹ = Aᴹ} uᴹ (outᶜ {r = r})) →
  _≡ω_ {A = Σω (Tm (Γ ▷F s) (A [ pF ]T)) (Tmᴹ (faceᶜ Γᴹ s) (Aᴹ [ outᶜ {r = s} ]ᶜ))} (_ , pulled {Aᴹ = Aᴹ} tᴹ (outᶜ {r = s})) (_ , pulled {Aᴹ = Aᴹ} uᴹ (outᶜ {r = s})) →
  _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)} (t , tᴹ) (u , uᴹ)
both-terms {Γᴹ = Γᴹ} {A} {Aᴹ} {t} {u} tᴹ uᴹ {r} {s} h a b = tm-same {Aᴹ = Aᴹ} tᴹ uᴹ (on-both {r = r} {s} h t u (fstω a) (fstω b)) λ Ψ γ x → either Ψ γ x (which Ψ (r [ γ ]I) (s [ γ ]I) (cong (_[ γ ]I) h))
  where
  at-face : {r : Int _} {X Y : Σω (Tm (_ ▷F r) (A [ pF ]T)) (Tmᴹ (faceᶜ Γᴹ r) (Aᴹ [ outᶜ {r = r} ]ᶜ))} → X ≡ω Y → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) →
    valued (kind-at Aᴹ x) (fst X [ γ ,F f ] refl) (value (snd X) Ψ (γ ,F f) (onto x f)) ≡ valued (kind-at Aᴹ x) (fst Y [ γ ,F f ] refl) (value (snd Y) Ψ (γ ,F f) (onto x f))
  at-face refl Ψ γ x f = refl
  either : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Which (r [ γ ]I) (s [ γ ]I) → valued (kind-at Aᴹ x) (t [ γ ] refl) (value tᴹ Ψ γ x) ≡ valued (kind-at Aᴹ x) (u [ γ ] refl) (value uᴹ Ψ γ x)
  either Ψ γ x (by-first f) = at-face {r} a Ψ γ x f
  either Ψ γ x (by-second f) = at-face {s} b Ψ γ x f

opaque
  unfolding type-of pFᵛ

  -- Types and terms are equal if they are equal on two faces that cover everything.
  on-both-types : {A B : Kan Γᵛ i} {r s : Int ⌊ Γᵛ ⌋} → r ∪ s ≡ finish → A [ pFᵛ {r = r} ]ᴷᵛ ≡ω B [ pFᵛ {r = r} ]ᴷᵛ → A [ pFᵛ {r = s} ]ᴷᵛ ≡ω B [ pFᵛ {r = s} ]ᴷᵛ → A ≡ω B
  on-both-types {A = A} {B} {r} {s} h a b = kan-whole (both-types (Whole-kan.val A) (Whole-kan.val B) {r} {s} h (kan-parts a) (kan-parts b))

  on-both-terms : {A : Tyᵛ Γᵛ i} {t u : Tmᵛ Γᵛ A} {r s : Int ⌊ Γᵛ ⌋} → r ∪ s ≡ finish → t [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ pFᵛ {r = r} ]ᵛ refl → t [ pFᵛ {r = s} ]ᵛ refl ≡ω u [ pFᵛ {r = s} ]ᵛ refl → t ≡ω u
  on-both-terms {A = A} {t} {u} {r} {s} h a b = whole-tm (both-terms {Aᴹ = Whole-ty.val A} (Whole-tm.val t) (Whole-tm.val u) {r} {s} h (tm-parts a) (tm-parts b))

unchanging-bothᵛ : {A : Kan (Γᵛ ▷Iᵛ) i} {r s : Int ⌊ Γᵛ ⌋} → Unchangingᵛ A r → Unchangingᵛ A s → Unchangingᵛ A (r ∪ s)
unchanging-bothᵛ {Γᵛ = Γᵛ} {A = A} {r} {s} c d = on-both-types {r = r [ pF ∘ pI ]I} {s [ pF ∘ pI ]I} (cong (_[ pI ]I) (on-face {r = r ∪ s}))
  (congω (_[ (_,Fᵛ_ {r = r} (pFᵛ {Γᵛ = Γᵛ} {r = r ∪ s} ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = r [ pF ∘ pI ]I}) on-face) ,Iᵛ (qI [ pF ]I) ]ᴷᵛ) c)
  (congω (_[ (_,Fᵛ_ {r = s} (pFᵛ {Γᵛ = Γᵛ} {r = r ∪ s} ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = s [ pF ∘ pI ]I}) on-face) ,Iᵛ (qI [ pF ]I) ]ᴷᵛ) d)

opaque
  unfolding type-of

  -- Where the start is the finish, all types are equal.
  nowhere-types : {A B : Kan Γᵛ i} → start {⌊ Γᵛ ⌋} ≡ finish → A ≡ω B
  nowhere-types {A = A} {B} e = kan-whole (types-equal (Whole-kan.val A) (Whole-kan.val B)
      (cong El (all-equal {A = U _} e (code (Whole-kan.syn A) refl) (code (Whole-kan.syn B) refl))) λ Ψ γ x → impossible (ends-apart Ψ (cong (_[ γ ]I) e)))
    where
    impossible : ∀ {ℓ} {P : Prop ℓ} → ⊥ᵖ → P
    impossible ()

  -- There, all terms of a type are equal too.
  nowhere-terms : {A : Tyᵛ Γᵛ i} → start {⌊ Γᵛ ⌋} ≡ finish → (t u : Tmᵛ Γᵛ A) → t ≡ω u
  nowhere-terms {A = A} e t u = whole-tm (tm-same {Aᴹ = Whole-ty.val A} (Whole-tm.val t) (Whole-tm.val u) (all-equal e (Whole-tm.syn t) (Whole-tm.syn u)) λ Ψ γ x → impossible (ends-apart Ψ (cong (_[ γ ]I) e)))
    where
    impossible : ∀ {ℓ} {P : Prop ℓ} → ⊥ᵖ → P
    impossible ()

unchanging-nowhereᵛ : {A : Kan (Γᵛ ▷Iᵛ) i} → Unchangingᵛ A start
unchanging-nowhereᵛ {Γᵛ = Γᵛ} = nowhere-types (cong (_[ pI ]I) (on-face {Γ = ⌊ Γᵛ ⌋} {r = start}))
