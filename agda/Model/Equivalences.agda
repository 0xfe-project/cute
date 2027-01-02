open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W
import Model.Functions as F
import Model.Pairs as Q
import Model.Paths as H

module Model.Equivalences (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) (F : F.Functions S K L) (Q : Q.Pairs S K L) (H : H.Paths S K L) where

open import Equality
open import Syntax.Contexts
open import Syntax.Paths using (Path)
open import Terms.Equivalences
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Model.Lifting S K L
open F S K L using (module Functions)
open Functions F
open Q S K L using (module Pairs)
open Pairs Q
open H S K L using (module Paths; module PathOperations)
open Paths H using (operations)
open PathOperations operations

private
  same-type : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ Bᴹ : Tyᴹ Γᴹ i A} → Bᴹ ≡ω Aᴹ → Aᴹ is Bᴹ
  same-type refl = refl

  stays : {Aᴹ : Tyᴹ Γᴹ i A} → Aᴹ is Aᴹ [ idᴹ ]Tᴹ
  stays = same-type [id]Tᴹ

  -- A type that does not use the last variable stays the same when that variable is replaced.
  unused-is : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {tᴹ : Tmᴹ Γᴹ Aᴹ t} (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) → Bᴹ [ pᴹ ]Tᴹ [ one tᴹ a ]Tᴹ ≡ω Bᴹ
  unused-is {Bᴹ = Bᴹ} a = (transω [∘]Tᴹ (transω (congω (Bᴹ [_]Tᴹ) (p∘ᴹ a)) [id]Tᴹ))

Arrowᴹ : Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i B → Tyᴹ Γᴹ i (Arrow A B)
Arrowᴹ Tᴹ Bᴹ = Πᴹ Tᴹ (Bᴹ [ pᴹ ]Tᴹ)

Arrow[]ᴹ : {Tᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {σᴹ : Subᴹ Δᴹ Γᴹ σ} → Arrowᴹ Tᴹ Bᴹ [ σᴹ ]Tᴹ ≡ω Arrowᴹ (Tᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ)
Arrow[]ᴹ {Tᴹ = Tᴹ} {Bᴹ} {σᴹ} = transω (Π[]ᴹ (same-type (symω [∘]Tᴹ))) (congω (Πᴹ (Tᴹ [ σᴹ ]Tᴹ)) (transω [∘]Tᴹ (transω (congω (Bᴹ [_]Tᴹ) (p∘ᴹ (same-type (symω [∘]Tᴹ)))) (symω [∘]Tᴹ))))

callᴹ : {Tᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {Dᴹ : Tyᴹ Γᴹ i B} → Tmᴹ Γᴹ (Arrowᴹ Tᴹ Bᴹ) t → Tmᴹ Γᴹ Tᴹ u → Bᴹ ≡ω Dᴹ → Tmᴹ Γᴹ Dᴹ (call {T = A} {B} t u)
callᴹ {Tᴹ = Tᴹ} {Bᴹ} fᴹ tᴹ d = appᴹ {Aᴹ = Tᴹ} {Bᴹ [ pᴹ ]Tᴹ} fᴹ refl tᴹ stays (same-type (transω (unused-is stays) d))

-- A type that does not use the place of a line is the same at the ends of the line.
at-end : {rᴹ : Intᴹ Γᴹ r} {σᴹ : Subᴹ Γᴹ Δᴹ σ} {Cᴹ : Tyᴹ Δᴹ i C} → Cᴹ [ σᴹ ]Tᴹ ≡ω Cᴹ [ σᴹ ∘ᴹ pIᴹ ]Tᴹ [ oneI rᴹ ]Tᴹ
at-end {σᴹ = σᴹ} {Cᴹ} = symω (transω [∘]Tᴹ (congω (Cᴹ [_]Tᴹ) (transω assᴹ (transω (congω (σᴹ ∘ᴹ_) pI∘ᴹ) idrᴹ))))

at-end-twice : {rᴹ : Intᴹ Γᴹ r} {δᴹ : Subᴹ Γᴹ Δᴹ δ} {σᴹ : Subᴹ Δᴹ Θᴹ σ} {Cᴹ : Tyᴹ Θᴹ i C} → Cᴹ [ σᴹ ]Tᴹ [ δᴹ ]Tᴹ ≡ω Cᴹ [ σᴹ ∘ᴹ δᴹ ∘ᴹ pIᴹ ]Tᴹ [ oneI rᴹ ]Tᴹ
at-end-twice {rᴹ = rᴹ} {Cᴹ = Cᴹ} = transω [∘]Tᴹ (transω at-end (congω (λ δᴹ → Cᴹ [ δᴹ ]Tᴹ [ oneI rᴹ ]Tᴹ) assᴹ))

-- The equation that the elements of a fibre come with
fibre-lineᴹ : (Tᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) → Tmᴹ Γᴹ (Arrowᴹ Tᴹ Bᴹ) t → Tmᴹ Γᴹ Bᴹ u → Tyᴹ (Γᴹ ▷ᴹ Tᴹ) i (Path (B [ p ∘ pI ]T) (call {T = A [ p ]T} {B [ p ]T} (t [ p ] refl) (q refl)) (u [ p ] refl))
fibre-lineᴹ Tᴹ Bᴹ fᴹ yᴹ = Pathᴹ (Bᴹ [ pᴹ {Aᴹ = Tᴹ} ∘ᴹ pIᴹ ]Tᴹ)
  (callᴹ {Tᴹ = Tᴹ [ pᴹ ]Tᴹ} {Bᴹ [ pᴹ ]Tᴹ} (fᴹ [ pᴹ ]ᴹ same-type Arrow[]ᴹ) (qᴹ refl) at-end)
  (yᴹ [ pᴹ ]ᴹ same-type at-end)

-- The equation between the chosen element and any other
single-pathᴹ : (Fᴹ : Tyᴹ Γᴹ i A) → Tyᴹ (Γᴹ ▷ᴹ Fᴹ ▷ᴹ Fᴹ [ pᴹ ]Tᴹ) i (Path (A [ p ∘ p ∘ pI ]T) (q refl [ p ] refl) (q refl))
single-pathᴹ Fᴹ = Pathᴹ (Fᴹ [ pᴹ {Aᴹ = Fᴹ} ∘ᴹ pᴹ {Aᴹ = Fᴹ [ pᴹ ]Tᴹ} ∘ᴹ pIᴹ ]Tᴹ)
  (qᴹ {Aᴹ = Fᴹ} refl [ pᴹ {Aᴹ = Fᴹ [ pᴹ ]Tᴹ} ]ᴹ same-type at-end-twice) (qᴹ {Aᴹ = Fᴹ [ pᴹ ]Tᴹ} (same-type at-end-twice))

opaque
  unfolding Fibre

  Fibreᴹ : (Tᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) → Tmᴹ Γᴹ (Arrowᴹ Tᴹ Bᴹ) t → Tmᴹ Γᴹ Bᴹ u → Tyᴹ Γᴹ i (Fibre A B t u)
  Fibreᴹ Tᴹ Bᴹ fᴹ yᴹ = Σᴹ Tᴹ (fibre-lineᴹ Tᴹ Bᴹ fᴹ yᴹ)

opaque
  unfolding Single

  Singleᴹ : Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i (Single A)
  Singleᴹ Fᴹ = Σᴹ Fᴹ (Πᴹ (Fᴹ [ pᴹ ]Tᴹ) (single-pathᴹ Fᴹ))

opaque
  unfolding Proven

  Provenᴹ : (Tᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) → Tmᴹ Γᴹ (Arrowᴹ Tᴹ Bᴹ) t → Tyᴹ Γᴹ i (Proven A B t)
  Provenᴹ {A = A} {B = B} {t = t} Tᴹ Bᴹ fᴹ = Πᴹ Bᴹ (Singleᴹ (Fibreᴹ {t = t [ p ] refl} {q refl} (Tᴹ [ pᴹ {Aᴹ = Bᴹ} ]Tᴹ) (Bᴹ [ pᴹ {Aᴹ = Bᴹ} ]Tᴹ)
    (_[_]ᴹ_ {Bᴹ = Arrowᴹ (Tᴹ [ pᴹ ]Tᴹ) (Bᴹ [ pᴹ ]Tᴹ)} fᴹ (pᴹ {Aᴹ = Bᴹ}) (same-type (Arrow[]ᴹ {Tᴹ = Tᴹ} {Bᴹ} {pᴹ}))) (qᴹ {Aᴹ = Bᴹ} refl)))

opaque
  unfolding Equivalence map-to

  Equivalenceᴹ : Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i B → Tyᴹ Γᴹ i (Equivalence A B)
  Equivalenceᴹ {A = A} {B = B} Tᴹ Bᴹ = Σᴹ (Arrowᴹ Tᴹ Bᴹ) (Provenᴹ {t = q refl} (Tᴹ [ pᴹ {Aᴹ = Arrowᴹ Tᴹ Bᴹ} ]Tᴹ) (Bᴹ [ pᴹ {Aᴹ = Arrowᴹ Tᴹ Bᴹ} ]Tᴹ)
    (qᴹ {Aᴹ = Arrowᴹ Tᴹ Bᴹ} (same-type (Arrow[]ᴹ {Tᴹ = Tᴹ} {Bᴹ} {pᴹ}))))

  map-ofᴹ : {Tᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} → Tmᴹ Γᴹ (Equivalenceᴹ Tᴹ Bᴹ) t → Tmᴹ Γᴹ (Arrowᴹ Tᴹ Bᴹ) (map-of {T = A} {B} t)
  map-ofᴹ {Tᴹ = Tᴹ} {Bᴹ} eᴹ = part₁ᴹ {Aᴹ = Arrowᴹ Tᴹ Bᴹ} eᴹ refl refl
