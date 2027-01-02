import Cubes.Decisions

module Valued.GlueOperations (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Gluing
open import Syntax.Glued
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions

-- The operations of glued types, for a gluing and types that are given in another way
unglue-from : (g : Gluingᵛ Γᵛ i) {X D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ X → X ≡ω Gluedᵛ g → D ≡ω type-of (belowᵛ g) → Tmᵛ Γᵛ D
unglue-from g t e d = unglueᵛ g (t [ idᵛ ]ᵛ symω e) d

unglue-syn : (g : Gluingᵛ Γᵛ i) {X D : Tyᵛ Γᵛ i} (t : Tmᵛ Γᵛ X) (e : X ≡ω Gluedᵛ g) (d : D ≡ω type-of (belowᵛ g)) {h : Gluing ⌊ Γᵛ ⌋ i} → ⌊ g ⌋ᴳ ≡ h → (e' : ⌊ X ⌋ᵀ ≡ Glued h) (d' : ⌊ D ⌋ᵀ ≡ under h) →
  ⌊ unglue-from g t e d ⌋ᵗ ≡ unglue {g = h} ⌊ t ⌋ᵗ e' d'
unglue-syn g t refl d refl e' d' = refl

unglue-moved : (g : Gluingᵛ Γᵛ i) {h : Gluingᵛ Δᵛ i} (σ : Subᵛ Δᵛ Γᵛ) → h ≡ω g [ σ ]ᴳᵛ → {X D : Tyᵛ Γᵛ i} {Y : Tyᵛ Δᵛ i} (t : Tmᵛ Γᵛ X) (e : X ≡ω Gluedᵛ g) (d : D ≡ω type-of (belowᵛ g)) (e' : Y ≡ω D [ σ ]ᵛᵀ) (e'' : X [ σ ]ᵛᵀ ≡ω Gluedᵛ h) (d' : Y ≡ω type-of (belowᵛ h)) →
  unglue-from g t e d [ σ ]ᵛ e' ≡ω unglue-from h (t [ σ ]ᵛ refl) e'' d'
unglue-moved g σ refl t refl d e' e'' d' = refl

glue-syn : (g : Gluingᵛ Γᵛ i) {X : Tyᵛ Γᵛ i} (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (e : X ≡ω Gluedᵛ g) → ⌊ glueᵛ g t b h e ⌋ᵗ ≡ glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) (same-types e)
glue-syn g t b h refl = refl

glue-moved : (g : Gluingᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) {x : Sourceᵛ Δᵛ i} {m : Tmᵛ (Δᵛ ▷Fᵛ faceᵛ g [ ⌊ σ ⌋ˢ ]I) (Arrowᵛ (type-of (topᵛ g [ _↑Fᵛ {r = faceᵛ g} σ ]ᴷᵛ)) (type-of (belowᵛ g [ σ ]ᴷᵛ) [ pFᵛ {r = faceᵛ g [ ⌊ σ ⌋ˢ ]I} ]ᵛᵀ))}
  (h : Givesᵛ x (faceᵛ g [ ⌊ σ ⌋ˢ ]I) (topᵛ g [ _↑Fᵛ {r = faceᵛ g} σ ]ᴷᵛ) (belowᵛ g [ σ ]ᴷᵛ) m) → x ≡ω sourceᵛ g [ σ ]ˢᵛ → m ≡ω mapᵛ g [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl →
  {X : Tyᵛ Γᵛ i} {Y : Tyᵛ Δᵛ i} (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (f : Fitsᵛ g t b) (e : X ≡ω Gluedᵛ g) (e' : Y ≡ω X [ σ ]ᵛᵀ) → let g' = gluingᵛ x (faceᵛ g [ ⌊ σ ⌋ˢ ]I) (topᵛ g [ _↑Fᵛ {r = faceᵛ g} σ ]ᴷᵛ) (belowᵛ g [ σ ]ᴷᵛ) m h in
  (f' : Fitsᵛ g' (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl)) (e'' : Y ≡ω Gluedᵛ g') → glueᵛ g t b f e [ σ ]ᵛ e' ≡ω glueᵛ g' (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) f' e''
glue-moved g σ h refl refl t b f e e' f' e'' = refl

unglue-glued : (g : Gluingᵛ Γᵛ i) {X D : Tyᵛ Γᵛ i} (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (e e' : X ≡ω Gluedᵛ g) (d : D ≡ω type-of (belowᵛ g)) →
  unglue-from g (glueᵛ g t b h e) e' d ≡ω b [ idᵛ ]ᵛ d
unglue-glued g t b h refl e' d = unglue-glueᵛ g t b h d

glued-reached : (g : Gluingᵛ Γᵛ i) {X : Tyᵛ Γᵛ i} (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (f : faceᵛ g ≡ finish) (e : X ≡ω Gluedᵛ g) (e' : X ≡ω type-of (topᵛ g) [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᵛᵀ) →
  glueᵛ g t b h e ≡ω t [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᵛ e'
glued-reached g t b h f e refl = glue-reachedᵛ g t b h f

unglued-reached : (g : Gluingᵛ Γᵛ i) {X : Tyᵛ Γᵛ i} (t : Tmᵛ Γᵛ X) (e : X ≡ω Gluedᵛ g) (e' : type-of (topᵛ g) ≡ω X [ pFᵛ {r = faceᵛ g} ]ᵛᵀ) → Fitsᵛ g (t [ pFᵛ {r = faceᵛ g} ]ᵛ e') (unglue-from g t e refl)
unglued-reached g t refl e' = unglue-reachedᵛ g t

glued-unglued : (g : Gluingᵛ Γᵛ i) {X : Tyᵛ Γᵛ i} (t : Tmᵛ Γᵛ X) (e : X ≡ω Gluedᵛ g) (e' : type-of (topᵛ g) ≡ω X [ pFᵛ {r = faceᵛ g} ]ᵛᵀ) {b : Tmᵛ Γᵛ (type-of (belowᵛ g))} → b ≡ω unglue-from g t e refl → (h : Fitsᵛ g (t [ pFᵛ {r = faceᵛ g} ]ᵛ e') b) →
  glueᵛ g (t [ pFᵛ {r = faceᵛ g} ]ᵛ e') b h e ≡ω t
glued-unglued g t refl e' refl h = glue-unglueᵛ g t
