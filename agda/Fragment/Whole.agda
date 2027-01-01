module Fragment.Whole where

open import Equality
import Fragment.Contexts as F
import Fragment.Functions as F
import Fragment.Pairs as F
import Fragment.Paths as F
import Fragment.Places as F
import Fragment.Universes as F
open import Fragment.Induction
open import Fragment.Translation
open import Syntax.Contexts
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Universes
open import Terms.Larger
open import Terms.TwoUniverses

open Hold model
open Context-in
open Substitution-in
open Type-in
open Term-in
open Place-in

-- A context, a type and a term of the smaller language, in the whole one
whole-context : F.Con → Con
whole-context Γ = con (every-con Γ)

whole-type : {Γ : F.Con} → F.Ty Γ i → Ty (whole-context Γ) i
whole-type A = ty (every-ty A)

whole-term : {Γ : F.Con} {A : F.Ty Γ i} → F.Tm Γ A → Tm (whole-context Γ) (whole-type A)
whole-term t = tm (every-tm t)

private variable
  Γ' : F.Con

-- Each form of type stays what it is.
whole-functions : {A : F.Ty Γ' i} {B : F.Ty (Γ' F.▷ A) j} {s : k ≡ larger i j} → whole-type (F.Π A B s) ≡ Π (whole-type A) (whole-type B) s
whole-functions = refl

whole-pairs : {A : F.Ty Γ' i} {B : F.Ty (Γ' F.▷ A) j} {s : k ≡ larger i j} → whole-type (F.Σ A B s) ≡ Σ (whole-type A) (whole-type B) s
whole-pairs = refl

whole-universe : whole-type (F.U {Γ'} i) ≡ U i
whole-universe = refl

whole-sub : {Δ' Γ' : F.Con} → F.Sub Δ' Γ' → Sub (whole-context Δ') (whole-context Γ')
whole-sub σ = sub (every-sub σ)

whole-int : F.Int Γ' → Int (whole-context Γ')
whole-int r = int (every-int r)

-- The ends of a path are kept apart from the type they are at, so the type of a path only becomes the expected one in here.
opaque
  unfolding over

  whole-paths : {A : F.Ty (Γ' F.▷I) i} {s : F.Tm Γ' (A F.[ F.⟨ F.start ⟩I ]T)} {e : F.Tm Γ' (A F.[ F.⟨ F.finish ⟩I ]T)} →
    whole-type (F.Path A s e) ≡ Path (whole-type A) (whole-term s) (whole-term e)
  whole-paths = refl
