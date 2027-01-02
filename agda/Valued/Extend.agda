import Cubes.Decisions

module Valued.Extend (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.Equivalences
open import Terms.Nearest
import Terms.Extension
open import Terms.Agreeing
open import Valued.Agreeing Variables
open import Terms.Ways using (Meeting; compose)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Nearest Variables decisions
open import Valued.Ways Variables decisions

opaque
  unfolding approach

  approachᵛ : {Γ : Conᵛ} (F : Kan Γ i) → Tmᵛ Γ (type-of (Singleᴷ F)) → Tmᵛ Γ (type-of F) → Tmᵛ (Γ ▷Iᵛ) (type-of F [ pIᵛ ]ᵛᵀ)
  approachᵛ F s z = approach-atᵛ {F = F [ pIᵛ ]ᴷᵛ} (s [ pIᵛ ]ᵛ refl) refl (z [ pIᵛ ]ᵛ refl) qI refl

  syn-approach : {Γ : Conᵛ} (F : Kan Γ i) (s : Tmᵛ Γ (type-of (Singleᴷ F))) (z : Tmᵛ Γ (type-of F)) → ⌊ approachᵛ F s z ⌋ᵗ ≡ approach {F = ⌊ type-of F ⌋ᵀ} ⌊ s ⌋ᵗ ⌊ z ⌋ᵗ
  syn-approach F s z = refl

  approach-placeᵛ : {Γ Δ : Conᵛ} (F : Kan Γ i) (s : Tmᵛ Γ (type-of (Singleᴷ F))) (z : Tmᵛ Γ (type-of F)) (σ : Subᵛ Δ Γ) (k : Int ⌊ Δ ⌋) →
    approachᵛ F s z [ σ ,Iᵛ k ]ᵛ refl ≡ω approach-atᵛ {F = F [ σ ]ᴷᵛ} (s [ σ ]ᵛ refl) refl (z [ σ ]ᵛ refl) k refl
  approach-placeᵛ F s z σ k = refl

  approach-beginsᵛ : {Γ Δ : Conᵛ} (F : Kan Γ i) (s : Tmᵛ Γ (type-of (Singleᴷ F))) (z : Tmᵛ Γ (type-of F)) (σ : Subᵛ Δ Γ) → approachᵛ F s z [ σ ,Iᵛ start ]ᵛ refl ≡ω centerᵛ {F = F [ σ ]ᴷᵛ} (s [ σ ]ᵛ refl) refl refl
  approach-beginsᵛ F s z σ = approach-startᵛ {F = F [ σ ]ᴷᵛ} {s = s [ σ ]ᵛ refl} {refl} {z [ σ ]ᵛ refl} {refl}

  approach-endsᵛ : {Γ Δ : Conᵛ} (F : Kan Γ i) (s : Tmᵛ Γ (type-of (Singleᴷ F))) (z : Tmᵛ Γ (type-of F)) (σ : Subᵛ Δ Γ) → approachᵛ F s z [ σ ,Iᵛ finish ]ᵛ refl ≡ω z [ σ ]ᵛ refl
  approach-endsᵛ F s z σ = approach-finishᵛ {F = F [ σ ]ᴷᵛ} {s = s [ σ ]ᵛ refl} {refl} {z [ σ ]ᵛ refl} {refl}

  approach-moved : {Γ Δ : Conᵛ} (F : Kan Γ i) (s : Tmᵛ Γ (type-of (Singleᴷ F))) (z : Tmᵛ Γ (type-of F)) (σ : Subᵛ Δ Γ) →
    approachᵛ F s z [ σ ↑Iᵛ ]ᵛ refl ≡ω approachᵛ (F [ σ ]ᴷᵛ) (s [ σ ]ᵛ refl) (z [ σ ]ᵛ refl)
  approach-moved F s z σ = refl

-- Elements that are given on two faces, extended to the whole of a type that has one element, together with their values
module Extendᵛ {Γ : Conᵛ} {i : Nat} (F : Kan Γ i) (s : Tmᵛ Γ (type-of (Singleᴷ F))) (r o : Int ⌊ Γ ⌋) (u : Tmᵛ (Γ ▷Fᵛ r) (type-of F [ pFᵛ {r = r} ]ᵛᵀ)) (v : Tmᵛ (Γ ▷Fᵛ o) (type-of F [ pFᵛ {r = o} ]ᵛᵀ))
    (w : Agreeingᵛ (type-of F) r o u v) where

  way-on : (w : Int ⌊ Γ ⌋) → Tmᵛ (Γ ▷Fᵛ w) (type-of F [ pFᵛ {r = w} ]ᵛᵀ) → Tmᵛ (Γ ▷Fᵛ w ▷Iᵛ) (type-of F [ pFᵛ {r = w} ∘ᵛ pIᵛ ]ᵛᵀ)
  way-on w z = approachᵛ (F [ pFᵛ {r = w} ]ᴷᵛ) (s [ pFᵛ {r = w} ]ᵛ refl) z

  approaches-meetᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (k : Int ⌊ Δ ⌋) (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) →
    way-on r u [ _,Fᵛ_ {r = r} σ a ,Iᵛ k ]ᵛ refl ≡ω way-on o v [ _,Fᵛ_ {r = o} σ b ,Iᵛ k ]ᵛ refl
  approaches-meetᵛ {Δ} σ k a b = transω (approach-placeᵛ (F [ pFᵛ {r = r} ]ᴷᵛ) (s [ pFᵛ {r = r} ]ᵛ refl) u (_,Fᵛ_ {r = r} σ a) k)
    (transω (congω (λ (z : Tmᵛ Δ (type-of F [ σ ]ᵛᵀ)) → approach-atᵛ {F = F [ σ ]ᴷᵛ} (s [ σ ]ᵛ refl) refl z k refl) (agreeᵛ w σ a b))
      (symω (approach-placeᵛ (F [ pFᵛ {r = o} ]ᴷᵛ) (s [ pFᵛ {r = o} ]ᵛ refl) v (_,Fᵛ_ {r = o} σ b) k)))

  center-of : Tmᵛ Γ (type-of F)
  center-of = centerᵛ {F = F} s refl refl

  ways-meetᵛ : Meetingᵛ F r o (way-on r u) (way-on o v) center-of
  ways-meetᵛ = meetingᵛ (symω (approach-beginsᵛ (F [ pFᵛ {r = r} ]ᴷᵛ) (s [ pFᵛ {r = r} ]ᵛ refl) u idᵛ)) (symω (approach-beginsᵛ (F [ pFᵛ {r = o} ]ᴷᵛ) (s [ pFᵛ {r = o} ]ᵛ refl) v idᵛ)) approaches-meetᵛ

  opaque
    unfolding Terms.Extension.Extend.nearest

    nearestᵛ : Tmᵛ Γ (type-of F)
    nearestᵛ = composeᵛ F r o (way-on r u) (way-on o v) center-of ways-meetᵛ

    nearestᵛ-is : nearestᵛ ≡ω composeᵛ F r o (way-on r u) (way-on o v) center-of ways-meetᵛ
    nearestᵛ-is = refl

    nearest-firstᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → nearestᵛ [ σ ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = r} σ a ]ᵛ refl
    nearest-firstᵛ σ a = transω (compose-first F r o (way-on r u) (way-on o v) center-of ways-meetᵛ σ a) (approach-endsᵛ (F [ pFᵛ {r = r} ]ᴷᵛ) (s [ pFᵛ {r = r} ]ᵛ refl) u (_,Fᵛ_ {r = r} σ a))

    nearest-secondᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → nearestᵛ [ σ ]ᵛ refl ≡ω v [ _,Fᵛ_ {r = o} σ b ]ᵛ refl
    nearest-secondᵛ σ b = transω (compose-second F r o (way-on r u) (way-on o v) center-of ways-meetᵛ σ b) (approach-endsᵛ (F [ pFᵛ {r = o} ]ᴷᵛ) (s [ pFᵛ {r = o} ]ᵛ refl) v (_,Fᵛ_ {r = o} σ b))

    syn-nearest : (w' : Agreeing ⌊ type-of F ⌋ᵀ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ) →
      ⌊ nearestᵛ ⌋ᵗ ≡ Terms.Extension.Extend.nearest ⌊ type-of F ⌋ᵀ ⌊ s ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ w'
    syn-nearest w' = from (syn-approach (F [ pFᵛ {r = r} ]ᴷᵛ) (s [ pFᵛ {r = r} ]ᵛ refl) u) (syn-approach (F [ pFᵛ {r = o} ]ᴷᵛ) (s [ pFᵛ {r = o} ]ᵛ refl) v) refl {refl} {refl} {refl} P.ways-meet
      where
      module P = Terms.Extension.Extend ⌊ type-of F ⌋ᵀ ⌊ s ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ w'
      from : ∀ {x x' y y' a a'} → x ≡ x' → y ≡ y' → a ≡ a' → {e : ⌊ way-on r u ⌋ᵗ ≡ x} {e' : ⌊ way-on o v ⌋ᵗ ≡ y} {e'' : ⌊ center-of ⌋ᵗ ≡ a} (m : Meeting ⌊ type-of F ⌋ᵀ r o x' y' a') → ⌊ nearestᵛ ⌋ᵗ ≡ compose ⌊ type-of F ⌋ᵀ r o x' y' a' m
      from refl refl refl {refl} {refl} {refl} m = syn-compose F r o (way-on r u) (way-on o v) center-of ways-meetᵛ m

module _ {Γ Δ : Conᵛ} {i : Nat} (F : Kan Γ i) (s : Tmᵛ Γ (type-of (Singleᴷ F))) (r o : Int ⌊ Γ ⌋) (u : Tmᵛ (Γ ▷Fᵛ r) (type-of F [ pFᵛ {r = r} ]ᵛᵀ)) (v : Tmᵛ (Γ ▷Fᵛ o) (type-of F [ pFᵛ {r = o} ]ᵛᵀ))
    (w : Agreeingᵛ (type-of F) r o u v) (σ : Subᵛ Δ Γ)
    (w' : Agreeingᵛ (type-of F [ σ ]ᵛᵀ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = r} σ ]ᵛ refl) (v [ _↑Fᵛ {r = o} σ ]ᵛ refl)) where
  private
    module Before = Extendᵛ F s r o u v w
    module After = Extendᵛ (F [ σ ]ᴷᵛ) (s [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = r} σ ]ᵛ refl) (v [ _↑Fᵛ {r = o} σ ]ᵛ refl) w'

    r-moved = approach-moved (F [ pFᵛ {r = r} ]ᴷᵛ) (s [ pFᵛ {r = r} ]ᵛ refl) u (_↑Fᵛ {r = r} σ)
    o-moved = approach-moved (F [ pFᵛ {r = o} ]ᴷᵛ) (s [ pFᵛ {r = o} ]ᵛ refl) v (_↑Fᵛ {r = o} σ)

    moved-meeting : ∀ {x x' y y'} → x ≡ω x' → y ≡ω y' → Meetingᵛ (F [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x' y' After.center-of → Meetingᵛ (F [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x y After.center-of
    moved-meeting refl refl m = m

  nearest-moved : Before.nearestᵛ [ σ ]ᵛ refl ≡ω After.nearestᵛ
  nearest-moved = transω (moved-terms σ Before.nearestᵛ-is) (transω
    (compose-moved F r o (Before.way-on r u) (Before.way-on o v) Before.center-of Before.ways-meetᵛ σ (moved-meeting r-moved o-moved After.ways-meetᵛ))
    (transω (same-compose (F [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) r-moved o-moved refl (moved-meeting r-moved o-moved After.ways-meetᵛ) After.ways-meetᵛ) (symω After.nearestᵛ-is)))

-- It only depends on the elements that are given.
same-nearest : {Γ : Conᵛ} (F : Kan Γ i) {s s' : Tmᵛ Γ (type-of (Singleᴷ F))} (r o : Int ⌊ Γ ⌋) {u u' : Tmᵛ (Γ ▷Fᵛ r) (type-of F [ pFᵛ {r = r} ]ᵛᵀ)} {v v' : Tmᵛ (Γ ▷Fᵛ o) (type-of F [ pFᵛ {r = o} ]ᵛᵀ)} →
  s ≡ω s' → u ≡ω u' → v ≡ω v' →
  (w : Agreeingᵛ (type-of F) r o u v)
  (w' : Agreeingᵛ (type-of F) r o u' v') →
  Extendᵛ.nearestᵛ F s r o u v w ≡ω Extendᵛ.nearestᵛ F s' r o u' v' w'
same-nearest F r o refl refl refl w w' = refl
