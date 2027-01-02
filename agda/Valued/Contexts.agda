module Valued.Contexts (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts

infixr 7 _∘ᵛ_
infixl 8 _[_]ᵛᵀ _[_]ᵛ_

record Whole-con : Setω₁ where
  constructor both
  field
    syn : Con
    val : Conᴹ syn

record Whole-sub (Δ Γ : Whole-con) : Setω where
  constructor both
  field
    syn : Sub (Whole-con.syn Δ) (Whole-con.syn Γ)
    val : Subᴹ (Whole-con.val Δ) (Whole-con.val Γ) syn

record Whole-ty (Γ : Whole-con) (i : Nat) : Setω where
  constructor both
  field
    syn : Ty (Whole-con.syn Γ) i
    val : Tyᴹ (Whole-con.val Γ) i syn

record Whole-tm (Γ : Whole-con) {i : Nat} (A : Whole-ty Γ i) : Setω where
  constructor both
  field
    syn : Tm (Whole-con.syn Γ) (Whole-ty.syn A)
    val : Tmᴹ (Whole-con.val Γ) (Whole-ty.val A) syn

is-type : {Γ : Whole-con} {A B : Whole-ty Γ i} → B ≡ω A → _is_ {Γᴹ = Whole-con.val Γ} (Whole-ty.val B) (Whole-ty.val A)
is-type refl = refl

-- Contexts, substitutions, types and terms together with their values. How they are made is only visible where it is needed.
opaque
  Conᵛ : Setω₁
  Conᵛ = Whole-con

  ⌊_⌋ : Conᵛ → Con
  ⌊ Γ ⌋ = Whole-con.syn Γ

opaque
  unfolding Conᵛ

  Subᵛ : Conᵛ → Conᵛ → Setω
  Subᵛ = Whole-sub

  Tyᵛ : Conᵛ → Nat → Setω
  Tyᵛ = Whole-ty

  ⌊_⌋ˢ : {Δ Γ : Conᵛ} → Subᵛ Δ Γ → Sub ⌊ Δ ⌋ ⌊ Γ ⌋
  ⌊ σ ⌋ˢ = Whole-sub.syn σ

  ⌊_⌋ᵀ : {Γ : Conᵛ} → Tyᵛ Γ i → Ty ⌊ Γ ⌋ i
  ⌊ A ⌋ᵀ = Whole-ty.syn A

opaque
  unfolding Conᵛ Subᵛ

  Tmᵛ : (Γ : Conᵛ) → Tyᵛ Γ i → Setω
  Tmᵛ Γ A = Whole-tm Γ A

  ⌊_⌋ᵗ : {Γ : Conᵛ} {A : Tyᵛ Γ i} → Tmᵛ Γ A → Tm ⌊ Γ ⌋ ⌊ A ⌋ᵀ
  ⌊ t ⌋ᵗ = Whole-tm.syn t

same-types : {Γ : Conᵛ} {A B : Tyᵛ Γ i} → B ≡ω A → ⌊ B ⌋ᵀ ≡ ⌊ A ⌋ᵀ
same-types refl = refl

variable
  Γᵛ Δᵛ Θᵛ Ξᵛ : Conᵛ

opaque
  unfolding Conᵛ Subᵛ Tmᵛ

  idᵛ : Subᵛ Γᵛ Γᵛ
  idᵛ = both id idᴹ

  _∘ᵛ_ : Subᵛ Δᵛ Γᵛ → Subᵛ Θᵛ Δᵛ → Subᵛ Θᵛ Γᵛ
  σ ∘ᵛ δ = both (Whole-sub.syn σ ∘ Whole-sub.syn δ) (Whole-sub.val σ ∘ᴹ Whole-sub.val δ)

  _[_]ᵛᵀ : Tyᵛ Γᵛ i → Subᵛ Δᵛ Γᵛ → Tyᵛ Δᵛ i
  A [ σ ]ᵛᵀ = both (Whole-ty.syn A [ Whole-sub.syn σ ]T) (Whole-ty.val A [ Whole-sub.val σ ]ᶜ)

  _[_]ᵛ_ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ Δᵛ i} → Tmᵛ Γᵛ A → (σ : Subᵛ Δᵛ Γᵛ) → B ≡ω A [ σ ]ᵛᵀ → Tmᵛ Δᵛ B
  _[_]ᵛ_ {A = A} {B} t σ e = both (Whole-tm.syn t [ Whole-sub.syn σ ] same-types e)
    (retype {Aᴹ = Whole-ty.val A [ Whole-sub.val σ ]ᶜ} {Whole-ty.val B} (is-type e) (pulled {Aᴹ = Whole-ty.val A} (Whole-tm.val t) (Whole-sub.val σ)))

  syn-id : ⌊ idᵛ {Γᵛ} ⌋ˢ ≡ id
  syn-id = refl
  syn-∘ : {σ : Subᵛ Δᵛ Γᵛ} {δ : Subᵛ Θᵛ Δᵛ} → ⌊ σ ∘ᵛ δ ⌋ˢ ≡ ⌊ σ ⌋ˢ ∘ ⌊ δ ⌋ˢ
  syn-∘ = refl
  syn-[]T : {A : Tyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → ⌊ A [ σ ]ᵛᵀ ⌋ᵀ ≡ ⌊ A ⌋ᵀ [ ⌊ σ ⌋ˢ ]T
  syn-[]T = refl

  assᵛ : {σ : Subᵛ Δᵛ Γᵛ} {δ : Subᵛ Θᵛ Δᵛ} {ν : Subᵛ Ξᵛ Θᵛ} → (σ ∘ᵛ δ) ∘ᵛ ν ≡ω σ ∘ᵛ (δ ∘ᵛ ν)
  assᵛ = refl
  idlᵛ : {σ : Subᵛ Δᵛ Γᵛ} → idᵛ ∘ᵛ σ ≡ω σ
  idlᵛ = refl
  idrᵛ : {σ : Subᵛ Δᵛ Γᵛ} → σ ∘ᵛ idᵛ ≡ω σ
  idrᵛ = refl
  [id]ᵛᵀ : {A : Tyᵛ Γᵛ i} → A [ idᵛ ]ᵛᵀ ≡ω A
  [id]ᵛᵀ = refl
  [∘]ᵛᵀ : {A : Tyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} {δ : Subᵛ Θᵛ Δᵛ} → A [ σ ]ᵛᵀ [ δ ]ᵛᵀ ≡ω A [ σ ∘ᵛ δ ]ᵛᵀ
  [∘]ᵛᵀ = refl
{-# REWRITE syn-id syn-∘ syn-[]T assᵛ idlᵛ idrᵛ [id]ᵛᵀ [∘]ᵛᵀ #-}

throughᵛ : (A : Tyᵛ Γᵛ i) {X : Tyᵛ Δᵛ i} {Y : Tyᵛ Θᵛ i} (σ : Subᵛ Δᵛ Γᵛ) (δ : Subᵛ Θᵛ Δᵛ) → Y ≡ω X [ δ ]ᵛᵀ → X ≡ω A [ σ ]ᵛᵀ → Y ≡ω A [ σ ∘ᵛ δ ]ᵛᵀ
throughᵛ A σ δ refl refl = refl

opaque
  unfolding Conᵛ Subᵛ Tmᵛ _∘ᵛ_

  syn-[] : {A : Tyᵛ Γᵛ i} {B : Tyᵛ Δᵛ i} {t : Tmᵛ Γᵛ A} {σ : Subᵛ Δᵛ Γᵛ} {e : B ≡ω A [ σ ]ᵛᵀ} → ⌊ t [ σ ]ᵛ e ⌋ᵗ ≡ ⌊ t ⌋ᵗ [ ⌊ σ ⌋ˢ ] same-types e
  syn-[] = refl
  [id]ᵛ : {A : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {e : A ≡ω A} → t [ idᵛ ]ᵛ e ≡ω t
  [id]ᵛ = refl
  [∘]ᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ Δᵛ i} {Y : Tyᵛ Θᵛ i} {t : Tmᵛ Γᵛ A} {σ : Subᵛ Δᵛ Γᵛ} {δ : Subᵛ Θᵛ Δᵛ} {e : X ≡ω A [ σ ]ᵛᵀ} {e' : Y ≡ω X [ δ ]ᵛᵀ} →
    (t [ σ ]ᵛ e) [ δ ]ᵛ e' ≡ω t [ σ ∘ᵛ δ ]ᵛ throughᵛ A σ δ e' e
  [∘]ᵛ {e = refl} {refl} = refl
{-# REWRITE syn-[] [id]ᵛ [∘]ᵛ #-}

infixl 5 _▷ᵛ_ _▷Iᵛ
infixl 5 _,_[_]ᵛ _,Iᵛ_

opaque
  unfolding Conᵛ Subᵛ Tmᵛ _∘ᵛ_

  _▷ᵛ_ : (Γ : Conᵛ) → Tyᵛ Γ i → Conᵛ
  Γ ▷ᵛ A = both (Whole-con.syn Γ ▷ Whole-ty.syn A) (Whole-con.val Γ ▷ᴹ Whole-ty.val A)

  _▷Iᵛ : Conᵛ → Conᵛ
  Γ ▷Iᵛ = both (Whole-con.syn Γ ▷I) (Whole-con.val Γ ▷Iᴹ)

  syn-▷ : {A : Tyᵛ Γᵛ i} → ⌊ Γᵛ ▷ᵛ A ⌋ ≡ ⌊ Γᵛ ⌋ ▷ ⌊ A ⌋ᵀ
  syn-▷ = refl
  syn-▷I : ⌊ Γᵛ ▷Iᵛ ⌋ ≡ ⌊ Γᵛ ⌋ ▷I
  syn-▷I = refl
{-# REWRITE syn-▷ syn-▷I #-}

opaque
  unfolding _▷ᵛ_

  pᵛ : {A : Tyᵛ Γᵛ i} → Subᵛ (Γᵛ ▷ᵛ A) Γᵛ
  pᵛ {A = A} = both p (pᴹ {Aᴹ = Whole-ty.val A})

  qᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ (Γᵛ ▷ᵛ A) i} → X ≡ω A [ pᵛ ]ᵛᵀ → Tmᵛ (Γᵛ ▷ᵛ A) X
  qᵛ {A = A} {X} e = both (q (same-types e)) (qᴹ {Aᴹ = Whole-ty.val A} {Xᴹ = Whole-ty.val X} (is-type e))

  _,_[_]ᵛ : {A : Tyᵛ Γᵛ i} (σ : Subᵛ Δᵛ Γᵛ) {X : Tyᵛ Δᵛ i} → Tmᵛ Δᵛ X → X ≡ω A [ σ ]ᵛᵀ → Subᵛ Δᵛ (Γᵛ ▷ᵛ A)
  _,_[_]ᵛ {A = A} σ {X} t e = both (_,_[_] {A = Whole-ty.syn A} (Whole-sub.syn σ) (Whole-tm.syn t) (same-types e))
    (pairᶜ {Aᴹ = Whole-ty.val A} {Xᴹ = Whole-ty.val X} (Whole-sub.val σ) (Whole-tm.val t) (is-type e))

  pIᵛ : Subᵛ (Γᵛ ▷Iᵛ) Γᵛ
  pIᵛ = both pI pIᴹ

  _,Iᵛ_ : Subᵛ Δᵛ Γᵛ → Int ⌊ Δᵛ ⌋ → Subᵛ Δᵛ (Γᵛ ▷Iᵛ)
  σ ,Iᵛ r = both (Whole-sub.syn σ ,I r) (_,Iᴹ_ {r = r} (Whole-sub.val σ) int)

  syn-p : {A : Tyᵛ Γᵛ i} → ⌊ pᵛ {A = A} ⌋ˢ ≡ p
  syn-p = refl
  syn-pI : ⌊ pIᵛ {Γᵛ} ⌋ˢ ≡ pI
  syn-pI = refl
  syn-,I : {σ : Subᵛ Δᵛ Γᵛ} {r : Int ⌊ Δᵛ ⌋} → ⌊ σ ,Iᵛ r ⌋ˢ ≡ ⌊ σ ⌋ˢ ,I r
  syn-,I = refl
  syn-, : {A : Tyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {t : Tmᵛ Δᵛ X} {e : X ≡ω A [ σ ]ᵛᵀ} → ⌊ _,_[_]ᵛ {A = A} σ t e ⌋ˢ ≡ _,_[_] {A = ⌊ A ⌋ᵀ} ⌊ σ ⌋ˢ ⌊ t ⌋ᵗ (same-types e)
  syn-, = refl
  p∘ᵛ : {A : Tyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {t : Tmᵛ Δᵛ X} {e : X ≡ω A [ σ ]ᵛᵀ} → pᵛ ∘ᵛ (_,_[_]ᵛ {A = A} σ t e) ≡ω σ
  p∘ᵛ = refl
{-# REWRITE syn-p syn-pI syn-,I syn-, p∘ᵛ #-}

substituted : {A : Tyᵛ Γᵛ i} {X : Tyᵛ Δᵛ i} {σ : Subᵛ Δᵛ Γᵛ} (δ : Subᵛ Θᵛ Δᵛ) → X ≡ω A [ σ ]ᵛᵀ → X [ δ ]ᵛᵀ ≡ω A [ σ ∘ᵛ δ ]ᵛᵀ
substituted δ refl = refl

newestᵛ : (A : Tyᵛ Γᵛ i) {X : Tyᵛ (Γᵛ ▷ᵛ A) i} {Y Z : Tyᵛ Δᵛ i} (σ : Subᵛ Δᵛ Γᵛ) (t : Tmᵛ Δᵛ Z) (e : Z ≡ω A [ σ ]ᵛᵀ) →
  X ≡ω A [ pᵛ ]ᵛᵀ → Y ≡ω X [ _,_[_]ᵛ {A = A} σ t e ]ᵛᵀ → Y ≡ω Z
newestᵛ A σ t e refl refl = symω e

opaque
  unfolding pᵛ

  syn-q : {A : Tyᵛ Γᵛ i} {X : Tyᵛ (Γᵛ ▷ᵛ A) i} {e : X ≡ω A [ pᵛ ]ᵛᵀ} → ⌊ qᵛ {A = A} e ⌋ᵗ ≡ q (same-types e)
  syn-q = refl
  ,∘ᵛ : {A : Tyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {t : Tmᵛ Δᵛ X} {e : X ≡ω A [ σ ]ᵛᵀ} {δ : Subᵛ Θᵛ Δᵛ} →
    _,_[_]ᵛ {A = A} σ t e ∘ᵛ δ ≡ω _,_[_]ᵛ {A = A} (σ ∘ᵛ δ) (t [ δ ]ᵛ refl) (substituted {A = A} {σ = σ} δ e)
  ,∘ᵛ {e = refl} = refl
  q[]ᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ (Γᵛ ▷ᵛ A) i} {σ : Subᵛ Δᵛ Γᵛ} {Y Z : Tyᵛ Δᵛ i} {t : Tmᵛ Δᵛ Z} {e : Z ≡ω A [ σ ]ᵛᵀ}
    {a : X ≡ω A [ pᵛ ]ᵛᵀ} {b : Y ≡ω X [ _,_[_]ᵛ {A = A} σ t e ]ᵛᵀ} →
    qᵛ {A = A} a [ _,_[_]ᵛ {A = A} σ t e ]ᵛ b ≡ω t [ idᵛ ]ᵛ newestᵛ A σ t e a b
  q[]ᵛ {e = refl} {refl} {refl} = refl
  pq∘ᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ (Γᵛ ▷ᵛ A) i} {Y : Tyᵛ Δᵛ i} {σ : Subᵛ Δᵛ (Γᵛ ▷ᵛ A)} {a : X ≡ω A [ pᵛ ]ᵛᵀ} {b : Y ≡ω X [ σ ]ᵛᵀ}
    {c : Y ≡ω A [ pᵛ ∘ᵛ σ ]ᵛᵀ} → _,_[_]ᵛ {A = A} (pᵛ ∘ᵛ σ) (qᵛ {A = A} a [ σ ]ᵛ b) c ≡ω σ
  pq∘ᵛ {A = A} {σ = σ} {refl} {refl} {c} = whole-sub (sub-equal _ _ λ Ψ γ x → pq-equal {Aᴹ = Whole-ty.val A} (go (Whole-sub.val σ) x))
    where
    whole-sub : ∀ {Δ Γ σ} {f g : Subᴹ (Whole-con.val Δ) (Whole-con.val Γ) σ} → f ≡ω g → _≡ω_ {A = Whole-sub Δ Γ} (both σ f) (both σ g)
    whole-sub refl = refl
  ,I∘ᵛ : {σ : Subᵛ Δᵛ Γᵛ} {r : Int ⌊ Δᵛ ⌋} {δ : Subᵛ Θᵛ Δᵛ} → (σ ,Iᵛ r) ∘ᵛ δ ≡ω (σ ∘ᵛ δ) ,Iᵛ (r [ ⌊ δ ⌋ˢ ]I)
  ,I∘ᵛ = refl
  pI∘ᵛ : {σ : Subᵛ Δᵛ Γᵛ} {r : Int ⌊ Δᵛ ⌋} → pIᵛ ∘ᵛ (σ ,Iᵛ r) ≡ω σ
  pI∘ᵛ = refl
  pqI∘ᵛ : {σ : Subᵛ Δᵛ (Γᵛ ▷Iᵛ)} → (pIᵛ ∘ᵛ σ) ,Iᵛ (qI [ ⌊ σ ⌋ˢ ]I) ≡ω σ
  pqI∘ᵛ {σ = σ} = whole-sub (pqI∘ᴹ {σᴹ = Whole-sub.val σ})
    where
    whole-sub : ∀ {Δ Γ σ} {f g : Subᴹ (Whole-con.val Δ) (Whole-con.val Γ) σ} → f ≡ω g → _≡ω_ {A = Whole-sub Δ Γ} (both σ f) (both σ g)
    whole-sub refl = refl
{-# REWRITE syn-q ,∘ᵛ q[]ᵛ pq∘ᵛ ,I∘ᵛ pI∘ᵛ pqI∘ᵛ #-}

pqᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ (Γᵛ ▷ᵛ A) i} {a a' : X ≡ω A [ pᵛ ]ᵛᵀ} → _,_[_]ᵛ {A = A} pᵛ (qᵛ a) a' ≡ω idᵛ
pqᵛ = pq∘ᵛ {σ = idᵛ} {b = refl}
pqIᵛ : _,Iᵛ_ {Γᵛ = Γᵛ} pIᵛ qI ≡ω idᵛ
pqIᵛ = pqI∘ᵛ {σ = idᵛ}
{-# REWRITE pqᵛ pqIᵛ #-}

-- A substitution into a context with a new place is given by its parts. The rule above does not apply by itself when σ is made of projections.
from-partsᵛ : (σ : Subᵛ Δᵛ (Γᵛ ▷Iᵛ)) → (pIᵛ ∘ᵛ σ) ,Iᵛ (qI [ ⌊ σ ⌋ˢ ]I) ≡ω σ
from-partsᵛ σ = refl

_↑ᵛ : {A : Tyᵛ Γᵛ i} (σ : Subᵛ Δᵛ Γᵛ) → Subᵛ (Δᵛ ▷ᵛ A [ σ ]ᵛᵀ) (Γᵛ ▷ᵛ A)
_↑ᵛ {A = A} σ = _,_[_]ᵛ {A = A} (σ ∘ᵛ pᵛ) (qᵛ refl) refl

_↑Iᵛ : Subᵛ Δᵛ Γᵛ → Subᵛ (Δᵛ ▷Iᵛ) (Γᵛ ▷Iᵛ)
σ ↑Iᵛ = (σ ∘ᵛ pIᵛ) ,Iᵛ qI

⟨_⟩ᵛ : {A : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ A → Subᵛ Γᵛ (Γᵛ ▷ᵛ A)
⟨_⟩ᵛ {A = A} t = _,_[_]ᵛ {A = A} idᵛ t refl

⟨_⟩Iᵛ : Int ⌊ Γᵛ ⌋ → Subᵛ Γᵛ (Γᵛ ▷Iᵛ)
⟨ r ⟩Iᵛ = idᵛ ,Iᵛ r

type-at : {C : Tyᵛ Γᵛ i} {X : Tyᵛ Δᵛ i} {D : Tyᵛ Γᵛ i} (σ : Subᵛ Δᵛ Γᵛ) → X ≡ω C [ σ ]ᵛᵀ → C ≡ω D → X ≡ω D [ σ ]ᵛᵀ
type-at σ e refl = e
