module Syntax.SumOperations where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Sums
open import Syntax.Kan

-- The element of the first type or of the second type that an element of a sum comes from, or a given one if it comes from the other type
left-or : {A B : Ty Γ i} → Tm Γ A → Tm Γ (Sum A B) → Tm Γ A
left-or {A = A} {B} d t = cases {A = A} {B} (A [ p ]T) (q refl) (d [ p ] refl) t refl

right-or : {A B : Ty Γ i} → Tm Γ B → Tm Γ (Sum A B) → Tm Γ B
right-or {A = A} {B} d t = cases {A = A} {B} (B [ p ]T) (d [ p ] refl) (q refl) t refl

inl-same : {A B : Ty Γ i} {t u : Tm Γ A} → inl {A = A} {B} t refl ≡ inl u refl → t ≡ u
inl-same {t = t} = cong (left-or t)

inr-same : {A B : Ty Γ i} {t u : Tm Γ B} → inr {A = A} {B} t refl ≡ inr u refl → t ≡ u
inr-same {t = t} = cong (right-or t)

-- Elements of a sum are carried and composed in the type they come from.
postulate
  transp-inl : (A B : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Sum A B) r) (c' : Unchanging A r) (t : Tm Γ (A [ ⟨ start ⟩I ]T)) →
    transp (Sum A B) r c (inl t refl) refl ≡ inl {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ]T} (transp A r c' t refl) refl
  transp-inr : (A B : Ty (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Sum A B) r) (c' : Unchanging B r) (t : Tm Γ (B [ ⟨ start ⟩I ]T)) →
    transp (Sum A B) r c (inr t refl) refl ≡ inr {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ]T} (transp B r c' t refl) refl
  comp-inl : (A B : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (a : Tm Γ A)
    (b : inl {A = A [ pF {r = r} ]T} {B [ pF ]T} (a [ pF {r = r} ] refl) refl ≡ inl (u [ sides-start c ] refl) refl) →
    comp {A = Sum A B} {r} {s} c (inl u refl) (inl a refl) b refl ≡ inl {A = A} {B} (comp {A = A} {r} {s} c u a (inl-same b) refl) refl
  comp-inr : (A B : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (B [ pI ∘ pF ]T)) (a : Tm Γ B)
    (b : inr {A = A [ pF {r = r} ]T} {B [ pF ]T} (a [ pF {r = r} ] refl) refl ≡ inr (u [ sides-start c ] refl) refl) →
    comp {A = Sum A B} {r} {s} c (inr u refl) (inr a refl) b refl ≡ inr {A = A} {B} (comp {A = B} {r} {s} c u a (inr-same b) refl) refl
