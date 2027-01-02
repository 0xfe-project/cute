module Terms.Sides where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Faces
open import Terms.Agreeing
open import Terms.JoinedFaces

-- A side of a composition is a face and a line of elements on it. All sides of a composition together are one side on the union of their faces.
record Side {Γ : Con} (A : Ty Γ i) : Set where
  constructor side
  field
    face : Int Γ
    line : Tm (Γ ▷F face ▷I) (A [ pF ∘ pI ]T)
open Side public

_[_]ˢ : Side A → (σ : Sub Δ Γ) → Side (A [ σ ]T)
side r u [ σ ]ˢ = side (r [ σ ]I) (u [ σ ↑F ↑I ] refl)

-- What a side is at a place, seen from where its face holds
at-place : (S : Side A) (σ : Sub Δ Γ) → S .face [ σ ]I ≡ finish → Int Δ → Tm Δ (A [ σ ]T)
at-place S σ f l = S .line [ (_,F_ {r = S .face} σ f) ,I l ] refl

-- Two sides agree if they are the same wherever both faces hold.
Agree : {Γ : Con} {A : Ty Γ i} → Side A → Side A → Prop
Agree {Γ = Γ} S T = ∀ {Δ} (σ : Sub Δ Γ) (f : S .face [ σ ]I ≡ finish) (g : T .face [ σ ]I ≡ finish) (l : Int Δ) → at-place S σ f l ≡ at-place T σ g l

-- No side at all
no-side : {Γ : Con} {A : Ty Γ i} → Side A
no-side {A = A} = side start (absurd (cong (_[ pI ]I) on-face) (A [ pF ∘ pI ]T))

-- Two sides that agree, as one
module _ {Γ : Con} {A : Ty Γ i} (S T : Side A) (agree-at : Agree S T) where
  private
    over : (S : Side A) → Tm (Γ ▷I ▷F S .face [ pI ]I) (A [ pI ∘ pF ]T)
    over S = at-place S (pI ∘ pF) (on-face {r = S .face [ pI ]I}) (qI [ pF ]I)
    module J = Joined {A = A [ pI ]T} {r = S .face [ pI ]I} {T .face [ pI ]I} (over S) (over T) (agreeing λ σ f g → agree-at (pI ∘ σ) f g (qI [ σ ]I))

  both-sides : Side A
  both-sides = side (S .face ∪ T .face) (J.joined [ _,F_ {r = S .face [ pI ]I ∪ T .face [ pI ]I} (pF ↑I) (cong (_[ pI ]I) on-face) ] refl)

  both-first : ∀ {Δ} (σ : Sub Δ Γ) (h : both-sides .face [ σ ]I ≡ finish) (f : S .face [ σ ]I ≡ finish) (l : Int Δ) → at-place both-sides σ h l ≡ at-place S σ f l
  both-first σ h f l = J.joined-first (σ ,I l) h f

  both-second : ∀ {Δ} (σ : Sub Δ Γ) (h : both-sides .face [ σ ]I ≡ finish) (g : T .face [ σ ]I ≡ finish) (l : Int Δ) → at-place both-sides σ h l ≡ at-place T σ g l
  both-second σ h g l = J.joined-second (σ ,I l) h g

-- The composition with this side
Starts-at : Side A → Tm Γ A → Prop
Starts-at S a = a [ pF {r = S .face} ] refl ≡ S .line [ ⟨ start ⟩I ] refl

opaque
  composed : (A : Ty Γ i) (S : Side A) (a : Tm Γ A) → Starts-at S a → Tm Γ A
  composed A S a b = comp {A = A} {S .face} {S .face [ pI ]I} refl (at-place S (pI ∘ pF) (on-face {r = S .face [ pI ]I}) (qI [ pF ]I)) a b refl

  composed[] : (A : Ty Γ i) (S : Side A) (a : Tm Γ A) (b : Starts-at S a) (σ : Sub Δ Γ) (b' : Starts-at (S [ σ ]ˢ) (a [ σ ] refl)) → composed A S a b [ σ ] refl ≡ composed (A [ σ ]T) (S [ σ ]ˢ) (a [ σ ] refl) b'
  composed[] A S a b σ b' = refl

  composed-there : (A : Ty Γ i) (S : Side A) (a : Tm Γ A) (b : Starts-at S a) (f : S .face ≡ finish) → composed A S a b ≡ at-place S id f finish
  composed-there A S a b f = comp-reached {A = A} {S .face} {S .face [ pI ]I} {refl} f
