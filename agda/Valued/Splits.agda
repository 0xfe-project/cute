import Cubes.Decisions

module Valued.Splits (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Faces Variables
open import Cubes.Splits Variables decisions using (module Parts; values-meet; same-value)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables using (whole-tm)
open import Valued.Joins Variables using (tm-parts; same-terms; moved-terms)

secondᵛ : {r s : Int ⌊ Γᵛ ⌋} → Subᵛ (Γᵛ ▷Fᵛ r ▷Fᵛ s [ pF ]I) (Γᵛ ▷Fᵛ s)
secondᵛ {r = r} {s} = _,Fᵛ_ {r = s} (pFᵛ {r = r} ∘ᵛ pFᵛ {r = s [ pF ]I}) on-face

-- Terms on two faces are the same where the faces meet.
Agreeᵛ : {A : Tyᵛ Γᵛ i} {r s : Int ⌊ Γᵛ ⌋} → Tmᵛ (Γᵛ ▷Fᵛ r) (A [ pFᵛ ]ᵛᵀ) → Tmᵛ (Γᵛ ▷Fᵛ s) (A [ pFᵛ ]ᵛᵀ) → Prop
Agreeᵛ {r = r} {s} t u = t [ pFᵛ {r = s [ pF ]I} ]ᵛ refl ≡ω u [ secondᵛ {r = r} {s} ]ᵛ refl

opaque
  unfolding pFᵛ _[_]ᵛ_

  splitᵛ : {A C : Tyᵛ Γᵛ i} {r s : Int ⌊ Γᵛ ⌋} → r ∪ s ≡ finish → (t : Tmᵛ (Γᵛ ▷Fᵛ r) (A [ pFᵛ ]ᵛᵀ)) (u : Tmᵛ (Γᵛ ▷Fᵛ s) (A [ pFᵛ ]ᵛᵀ)) → Agreeᵛ {A = A} {r} {s} t u → C ≡ω A → Tmᵛ Γᵛ C
  splitᵛ {A = A} {C} {r} {s} h t u a e = both (split {A = Whole-ty.syn A} {r} {s} h (Whole-tm.syn t) (Whole-tm.syn u) (same-terms a) (same-types e))
    (retype {Aᴹ = Whole-ty.val A} {Whole-ty.val C} (is-type e)
      (Parts.wholeᶜ {Aᴹ = Whole-ty.val A} {r} {s} h (Whole-tm.val t) (Whole-tm.val u) (same-terms a) (values-meet {Aᴹ = Whole-ty.val A} {r} {s} {tᴹ = Whole-tm.val t} {Whole-tm.val u} (tm-parts a))))

  syn-split : {A C : Tyᵛ Γᵛ i} {r s : Int ⌊ Γᵛ ⌋} {h : r ∪ s ≡ finish} {t : Tmᵛ (Γᵛ ▷Fᵛ r) (A [ pFᵛ ]ᵛᵀ)} {u : Tmᵛ (Γᵛ ▷Fᵛ s) (A [ pFᵛ ]ᵛᵀ)} {a : Agreeᵛ {A = A} {r} {s} t u} {e : C ≡ω A} →
    ⌊ splitᵛ {A = A} {r = r} {s} h t u a e ⌋ᵗ ≡ split {A = ⌊ A ⌋ᵀ} {r} {s} h ⌊ t ⌋ᵗ ⌊ u ⌋ᵗ (same-terms a) (same-types e)
  syn-split = refl
  split[]ᵛ : {A C : Tyᵛ Γᵛ i} {r s : Int ⌊ Γᵛ ⌋} {h : r ∪ s ≡ finish} {t : Tmᵛ (Γᵛ ▷Fᵛ r) (A [ pFᵛ ]ᵛᵀ)} {u : Tmᵛ (Γᵛ ▷Fᵛ s) (A [ pFᵛ ]ᵛᵀ)} {a : Agreeᵛ {A = A} {r} {s} t u} {e : C ≡ω A}
    {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω C [ σ ]ᵛᵀ} →
    splitᵛ {A = A} {r = r} {s} h t u a e [ σ ]ᵛ e' ≡ω splitᵛ {A = A [ σ ]ᵛᵀ} {r = r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ]I} (cong (_[ ⌊ σ ⌋ˢ ]I) h) (t [ _↑Fᵛ {r = r} σ ]ᵛ refl) (u [ _↑Fᵛ {r = s} σ ]ᵛ refl)
      (moved-terms (_↑Fᵛ {r = s [ pF ]I} (_↑Fᵛ {r = r} σ)) a) (type-at σ e' e)
  split[]ᵛ {e = refl} {e' = refl} = refl

  split-firstᵛ : {A C : Tyᵛ Γᵛ i} {r s : Int ⌊ Γᵛ ⌋} {h : r ∪ s ≡ finish} {t : Tmᵛ (Γᵛ ▷Fᵛ r) (A [ pFᵛ ]ᵛᵀ)} {u : Tmᵛ (Γᵛ ▷Fᵛ s) (A [ pFᵛ ]ᵛᵀ)} {a : Agreeᵛ {A = A} {r} {s} t u} {e : C ≡ω A}
    (f : r ≡ finish) → splitᵛ {A = A} {r = r} {s} h t u a e ≡ω t [ _,Fᵛ_ {r = r} idᵛ f ]ᵛ e
  split-firstᵛ {A = A} {r = r} {s} {h} {t} {u} {a} {e = refl} f = whole-tm (same-term {Aᴹ = Whole-ty.val A} (split-first {A = Whole-ty.syn A} {r = r} {s} {h} {Whole-tm.syn t} {Whole-tm.syn u} {same-terms a} f) λ Ψ γ x →
      Parts.first-value {Aᴹ = Whole-ty.val A} {r} {s} h (Whole-tm.val t) (Whole-tm.val u) (same-terms a) (values-meet {Aᴹ = Whole-ty.val A} {r} {s} {tᴹ = Whole-tm.val t} {Whole-tm.val u} (tm-parts a)) Ψ γ x (cong (_[ γ ]I) f))

  split-secondᵛ : {A C : Tyᵛ Γᵛ i} {r s : Int ⌊ Γᵛ ⌋} {h : r ∪ s ≡ finish} {t : Tmᵛ (Γᵛ ▷Fᵛ r) (A [ pFᵛ ]ᵛᵀ)} {u : Tmᵛ (Γᵛ ▷Fᵛ s) (A [ pFᵛ ]ᵛᵀ)} {a : Agreeᵛ {A = A} {r} {s} t u} {e : C ≡ω A}
    (f : s ≡ finish) → splitᵛ {A = A} {r = r} {s} h t u a e ≡ω u [ _,Fᵛ_ {r = s} idᵛ f ]ᵛ e
  split-secondᵛ {A = A} {r = r} {s} {h} {t} {u} {a} {e = refl} f = whole-tm (same-term {Aᴹ = Whole-ty.val A} (split-second {A = Whole-ty.syn A} {r = r} {s} {h} {Whole-tm.syn t} {Whole-tm.syn u} {same-terms a} f) λ Ψ γ x →
      Parts.second-value {Aᴹ = Whole-ty.val A} {r} {s} h (Whole-tm.val t) (Whole-tm.val u) (same-terms a) (values-meet {Aᴹ = Whole-ty.val A} {r} {s} {tᴹ = Whole-tm.val t} {Whole-tm.val u} (tm-parts a)) Ψ γ x (cong (_[ γ ]I) f))
{-# REWRITE syn-split split[]ᵛ #-}
