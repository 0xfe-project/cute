import Cubes.Decisions

module Valued.GluedKinds (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedKan Variables decisions
open import Valued.GluedTypes Variables decisions
open import Valued.Equivalences Variables decisions

-- The glued type of any gluing, with its operations
kind-from : Sourceᵛ Γᵛ i → Kan Γᵛ i
kind-from (givenᵛ r T B e) = Glueᴷ r T B e
kind-from (composedᵛ r {s} c A B b) = Compositionᴷ r {s} c A B b

kind-type : {x : Sourceᵛ Γᵛ i} {r : Int ⌊ Γᵛ ⌋} {T : Kan (Γᵛ ▷Fᵛ r) i} {B : Kan Γᵛ i} {m : Tmᵛ (Γᵛ ▷Fᵛ r) (Arrowᵛ (type-of T) (type-of B [ pFᵛ {r = r} ]ᵛᵀ))} (h : Givesᵛ x r T B m) →
  type-of (kind-from x) ≡ω Gluedᵛ (gluingᵛ x r T B m h)
kind-type gives-givenᵛ = refl
kind-type gives-composedᵛ = refl

kind-moved : (x : Sourceᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → kind-from x [ σ ]ᴷᵛ ≡ω kind-from (x [ σ ]ˢᵛ)
kind-moved (givenᵛ r T B e) σ = Glueᴷ-moved r T B e σ
kind-moved (composedᵛ r {s} c A B b) σ = Compositionᴷ-moved r {s} c A B b σ

kind-reached : {x : Sourceᵛ Γᵛ i} {r : Int ⌊ Γᵛ ⌋} {T : Kan (Γᵛ ▷Fᵛ r) i} {B : Kan Γᵛ i} {m : Tmᵛ (Γᵛ ▷Fᵛ r) (Arrowᵛ (type-of T) (type-of B [ pFᵛ {r = r} ]ᵛᵀ))} (h : Givesᵛ x r T B m) (f : r ≡ finish) →
  kind-from x ≡ω T [ _,Fᵛ_ {r = r} idᵛ f ]ᴷᵛ
kind-reached {Γᵛ = Γᵛ} (gives-givenᵛ {r} {T} {B} {e}) f = Glueᴷ-reached {Δ = Γᵛ} r T B e f
kind-reached {Γᵛ = Γᵛ} (gives-composedᵛ {r} {s} {c} {A} {B} {b}) f = Compositionᴷ-reached {Δ = Γᵛ} r {s} c A B b f
