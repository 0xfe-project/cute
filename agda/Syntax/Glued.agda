module Syntax.Glued where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Universes
open import Syntax.Kan
open import Terms.Equivalences
open import Terms.Gluing

-- The type that a gluing gives. Its elements are elements of the type below, together with elements of the type on the face that the map takes to them.
postulate
  Glued : Gluing Γ i → Ty Γ i
  Glued[] : {g : Gluing Γ i} {σ : Sub Δ Γ} → Glued g [ σ ]T ≡ Glued (g [ σ ]ᴳ)
  Glued-reached : (g : Gluing Γ i) (f : face g ≡ finish) → Glued g ≡ on g [ _,F_ {r = face g} id f ]T
{-# REWRITE Glued[] #-}

-- On the face, the glued type is the type that is given there.
Glued-on : (g : Gluing Γ i) → Glued (g [ pF {r = face g} ]ᴳ) ≡ on g
Glued-on g = Glued-reached (g [ pF {r = face g} ]ᴳ) on-face

postulate
  unglue : {g : Gluing Γ i} {X D : Ty Γ i} → Tm Γ X → X ≡ Glued g → D ≡ under g → Tm Γ D
  unglue[] : {g : Gluing Γ i} {X D : Ty Γ i} {t : Tm Γ X} {e : X ≡ Glued g} {d : D ≡ under g} {σ : Sub Δ Γ} {Y : Ty Δ i} {e' : Y ≡ D [ σ ]T} →
    unglue {g = g} t e d [ σ ] e' ≡ unglue {g = g [ σ ]ᴳ} (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
{-# REWRITE unglue[] #-}

-- An element on the face fits an element of the type below if the map takes it there.
Fits : (g : Gluing Γ i) → Tm (Γ ▷F face g) (on g) → Tm Γ (under g) → Prop
Fits g t b = call (map g) t ≡ b [ pF {r = face g} ] refl

postulate
  glue : {g : Gluing Γ i} {X : Ty Γ i} (t : Tm (Γ ▷F face g) (on g)) (b : Tm Γ (under g)) → Fits g t b → X ≡ Glued g → Tm Γ X
  glue[] : {g : Gluing Γ i} {X : Ty Γ i} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} {h : Fits g t b} {e : X ≡ Glued g} {σ : Sub Δ Γ} {Y : Ty Δ i} {e' : Y ≡ X [ σ ]T} →
    glue {g = g} t b h e [ σ ] e' ≡ glue {g = g [ σ ]ᴳ} (t [ _↑F {r = face g} σ ] refl) (b [ σ ] refl) (cong (_[ _↑F {r = face g} σ ] refl) h) (trans e' (cong (_[ σ ]T) e))
  unglue-glue : {g : Gluing Γ i} {X D : Ty Γ i} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} {h : Fits g t b} {e e' : X ≡ Glued g} {d : D ≡ under g} →
    unglue {g = g} (glue {g = g} t b h e) e' d ≡ b [ id ] d
{-# REWRITE glue[] unglue-glue #-}

-- An element of a glued type on the face
on-the-face : (g : Gluing Γ i) → Tm Γ (Glued g) → Tm (Γ ▷F face g) (on g)
on-the-face g t = t [ pF {r = face g} ] sym (Glued-on g)

postulate
  -- On the face, an element is the one given there, and ungluing it is applying the map.
  glue-reached : (g : Gluing Γ i) (t : Tm (Γ ▷F face g) (on g)) (b : Tm Γ (under g)) (h : Fits g t b) (f : face g ≡ finish) →
    glue {g = g} t b h refl ≡ t [ _,F_ {r = face g} id f ] Glued-reached g f
  unglue-reached : (g : Gluing Γ i) (t : Tm Γ (Glued g)) → Fits g (on-the-face g t) (unglue {g = g} t refl refl)
  glue-unglue : (g : Gluing Γ i) (t : Tm Γ (Glued g)) → glue {g = g} (on-the-face g t) (unglue {g = g} t refl refl) (unglue-reached g t) refl ≡ t

-- The types of the core language. Compositions in a universe are types of their own.
Glue : (r : Int Γ) (T : Ty (Γ ▷F r) i) (B : Ty Γ i) → Tm (Γ ▷F r) (Equivalence T (B [ pF ]T)) → Ty Γ i
Glue r T B e = Glued (given-by r T B e)

postulate
  comp-U : {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (A : Tm (Γ ▷I ▷F s) (U i)) (B : Tm Γ (U i)) (b : B [ pF {r = r} ] refl ≡ A [ sides-start c ] refl) {X : Ty Γ (suc i)} (e : X ≡ U i) →
    comp {A = U i} {r} {s} c A B b e ≡ code (Glued (composed-by r {s} c (El A) (El B) (cong El b))) e
  transp-U : (r : Int Γ) (c : Unchanging {Γ} (U i) r) (t : Tm Γ (U i)) {D : Ty Γ (suc i)} (d : D ≡ U i) → transp {Γ} (U i) r c t d ≡ t [ id ] d
