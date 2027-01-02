import Cubes.Decisions

module Valued.GluedLine (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Terms.Equivalences using (call)
open import Terms.Gluing using (Gluing; _[_]ᴳ)
import Terms.Ways
open Terms.Ways using (Meeting)
open import Terms.GluedLine using (module Glued-line)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions
open import Valued.GluedSides Variables decisions using (at-topᵛ; mapped; unglue-topᵛ)
open import Valued.Ways Variables decisions
open import Valued.Covering Variables decisions using (unchanging-nowhereᵛ)

plain-gluing : {g h : Gluingᵛ Γᵛ i} → g ≡ω h → ⌊ g ⌋ᴳ ≡ ⌊ h ⌋ᴳ
plain-gluing refl = refl

-- The type on the face, where the face is reached
top-ofᵛ : (g : Gluingᵛ Γᵛ i) → faceᵛ g ≡ finish → Kan Γᵛ i
top-ofᵛ g f = topᵛ g [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᴷᵛ

top-sameᵛ : {g h : Gluingᵛ Γᵛ i} → g ≡ω h → (f : faceᵛ g ≡ finish) (f' : faceᵛ h ≡ finish) → top-ofᵛ g f ≡ω top-ofᵛ h f'
top-sameᵛ refl f f' = refl

moved-gluing : (g : Gluingᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) (τ : Subᵛ Θᵛ Δᵛ) → g [ σ ]ᴳᵛ [ τ ]ᴳᵛ ≡ω g [ σ ∘ᵛ τ ]ᴳᵛ
moved-gluing g σ τ = refl

-- The glued type stays the same where r is reached, and so does the type on the face together with how its elements are carried and composed.
record Unchangingᴳᵛ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) : Propω₁ where
  constructor unchangingᴳᵛ
  field
    glued-same : ∀ {Δ} (σ : Subᵛ Δ Γ) → r [ ⌊ σ ⌋ˢ ]I ≡ finish → (j k : Int ⌊ Δ ⌋) → Gluedᵛ (g [ σ ,Iᵛ j ]ᴳᵛ) ≡ω Gluedᵛ (g [ σ ,Iᵛ k ]ᴳᵛ)
    top-stays : Unchangingᵛ (topᵛ g [ _,Fᵛ_ {r = faceᵛ g} (pFᵛ {r = always (faceᵛ g)} ↑Iᵛ) (everywhere (faceᵛ g)) ]ᴷᵛ) (r [ pF ]I)
open Unchangingᴳᵛ public

moved-unchanging : {g : Gluingᵛ (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} → Unchangingᴳᵛ g r → (σ : Subᵛ Δᵛ Γᵛ) → Unchangingᴳᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I)
glued-same (moved-unchanging {g = g} c σ) τ f j k = glued-same c (σ ∘ᵛ τ) f j k
top-stays (moved-unchanging {g = g} {r} c σ) = moved-types {A = topᵛ g [ _,Fᵛ_ {r = faceᵛ g} (pFᵛ {r = always (faceᵛ g)} ↑Iᵛ) (everywhere (faceᵛ g)) ]ᴷᵛ} {r [ pF ]I} (top-stays c) (_↑Fᵛ {r = always (faceᵛ g)} σ)

-- An element of a glued type, carried along a line of gluings, together with the values
module Glued-lineᵛ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) where
  B : Kan (Γ ▷Iᵛ) i
  B = belowᵛ g

  g₁ : Gluingᵛ Γ i
  g₁ = g [ ⟨ finish ⟩Iᵛ ]ᴳᵛ

  o : Int ⌊ Γ ⌋
  o = always (faceᵛ g)

  whole-face : Subᵛ (Γ ▷Fᵛ o ▷Iᵛ) (Γ ▷Iᵛ ▷Fᵛ faceᵛ g)
  whole-face = _,Fᵛ_ {r = faceᵛ g} (pFᵛ {r = o} ↑Iᵛ) (everywhere (faceᵛ g))

  T : Kan (Γ ▷Fᵛ o ▷Iᵛ) i
  T = topᵛ g [ whole-face ]ᴷᵛ

  T-unchanging : Unchangingᵛ T (r [ pF ]I)
  T-unchanging = top-stays c

  top-start : Tmᵛ (Γ ▷Fᵛ o) (type-of T [ ⟨ start ⟩Iᵛ ]ᵛᵀ)
  top-start = at-topᵛ (g [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = o} ]ᴳᵛ) (everywhere-at (faceᵛ g) pF on-face start) (t [ pFᵛ {r = o} ]ᵛ refl)

  top-way : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of T)
  top-way = forthᵛ T (r [ pF ]I) T-unchanging top-start

  below-start : Tmᵛ Γ (type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ)
  below-start = unglueᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ) t refl

  -- Where the line stays the same, the given element is one of the glued type at every place.
  here : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) → Tmᵛ Δ (Gluedᵛ (g [ σ ,Iᵛ k ]ᴳᵛ))
  here σ f k = t [ σ ]ᵛ glued-same c σ f k start

  opaque
    still-line : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of B [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ)
    still-line = unglueᵛ (g [ pFᵛ {r = r} ↑Iᵛ ]ᴳᵛ) (here (pFᵛ {r = r} ∘ᵛ pIᵛ) (cong (_[ pI ]I) on-face) qI) refl

    still-line-is : still-line ≡ω unglueᵛ (g [ pFᵛ {r = r} ↑Iᵛ ]ᴳᵛ) (here (pFᵛ {r = r} ∘ᵛ pIᵛ) (cong (_[ pI ]I) on-face) qI) refl
    still-line-is = refl

    still-line-at : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) → still-line [ _,Fᵛ_ {r = r} σ f ,Iᵛ k ]ᵛ refl ≡ω unglueᵛ (g [ σ ,Iᵛ k ]ᴳᵛ) (here σ f k) refl
    still-line-at σ f k = refl

  -- On the face, the types there are the same at two places where the line stays the same.
  same-top : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (j k : Int ⌊ Δ ⌋) (h : faceᵛ g [ ⌊ σ ⌋ˢ ,I j ]I ≡ finish) (h' : faceᵛ g [ ⌊ σ ⌋ˢ ,I k ]I ≡ finish) →
    type-of (top-ofᵛ (g [ σ ,Iᵛ j ]ᴳᵛ) h) ≡ω type-of (top-ofᵛ (g [ σ ,Iᵛ k ]ᴳᵛ) h')
  same-top σ f j k h h' = transω (symω (Glued-reachedᵛ (g [ σ ,Iᵛ j ]ᴳᵛ) h)) (transω (glued-same c σ f j k) (Glued-reachedᵛ (g [ σ ,Iᵛ k ]ᴳᵛ) h'))

  top-line : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of B [ pFᵛ {r = o} ↑Iᵛ ]ᵛᵀ)
  top-line = mapped g whole-face top-way

  lines-meetᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (h : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → still-line [ _,Fᵛ_ {r = r} σ f ↑Iᵛ ]ᵛ refl ≡ω top-line [ _,Fᵛ_ {r = o} σ h ↑Iᵛ ]ᵛ refl
  lines-meetᵛ σ f h = transω (still-line-at (σ ∘ᵛ pIᵛ) (cong (_[ pI ]I) f) qI) (transω (symω (unglue-topᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (everywhere-at (faceᵛ g) (⌊ σ ⌋ˢ ∘ pI) (cong (_[ pI ]I) h) qI) (here (σ ∘ᵛ pIᵛ) (cong (_[ pI ]I) f) qI)))
    (congω (mapped g (whole-face ∘ᵛ (_,Fᵛ_ {r = o} σ h ↑Iᵛ))) (symω (forth-staysᵛ T (r [ pF ]I) T-unchanging top-start (_,Fᵛ_ {r = o} σ h ↑Iᵛ) (cong (_[ pI ]I) f)
      (same-top (σ ∘ᵛ pIᵛ) (cong (_[ pI ]I) f) qI start (everywhere-at (faceᵛ g) (⌊ σ ⌋ˢ ∘ pI) (cong (_[ pI ]I) h) qI) (everywhere-at (faceᵛ g) (⌊ σ ⌋ˢ ∘ pI) (cong (_[ pI ]I) h) start))))))

  still-arrives : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of B [ ⟨ finish ⟩Iᵛ ∘ᵛ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)
  still-arrives = arriveᵛ (B [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) still-line

  top-arrives : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of B [ ⟨ finish ⟩Iᵛ ∘ᵛ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)
  top-arrives = arriveᵛ (B [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) top-line

  middle-base : Tmᵛ Γ (type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
  middle-base = transpᵛ B start (unchanging-nowhereᵛ {A = B}) below-start refl

  arrivals-meetᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (k : Int ⌊ Δ ⌋) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (h : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → still-arrives [ _,Fᵛ_ {r = r} σ f ,Iᵛ k ]ᵛ refl ≡ω top-arrives [ _,Fᵛ_ {r = o} σ h ,Iᵛ k ]ᵛ refl
  arrivals-meetᵛ σ k f h = transω (moved-terms ⟨ k ⟩Iᵛ (arrive-moved (B [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) still-line (_,Fᵛ_ {r = r} σ f)))
    (transω (congω (λ (v : Tmᵛ (_ ▷Iᵛ) (type-of B [ σ ↑Iᵛ ]ᵛᵀ)) → arriveᵛ (B [ σ ↑Iᵛ ]ᴷᵛ) v [ ⟨ k ⟩Iᵛ ]ᵛ refl) (lines-meetᵛ σ f h))
      (symω (moved-terms ⟨ k ⟩Iᵛ (arrive-moved (B [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) top-line (_,Fᵛ_ {r = o} σ h)))))

  middle-meetingᵛ : Meetingᵛ (B [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) r o still-arrives top-arrives middle-base
  middle-meetingᵛ = meetingᵛ
    (transω (congω (λ v → transpᵛ (B [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = B [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ}) v refl) (symω (still-line-at (pFᵛ {r = r}) on-face start)))
      (symω (arrive-startᵛ (B [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) still-line)))
    (transω (congω (λ v → transpᵛ (B [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = B [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ}) v refl) (transω (symω (unglue-topᵛ (g [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = o} ]ᴳᵛ) (everywhere-at (faceᵛ g) pF on-face start) (t [ pFᵛ {r = o} ]ᵛ refl)))
        (congω (mapped g (whole-face ∘ᵛ ⟨ start ⟩Iᵛ)) (symω (forth-startᵛ T (r [ pF ]I) T-unchanging top-start)))))
      (symω (arrive-startᵛ (B [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) top-line)))
    arrivals-meetᵛ

  -- The element below at the finish, before it is changed on the face there
  opaque
    middleᵛ : Tmᵛ Γ (type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    middleᵛ = composeᵛ (B [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) r o still-arrives top-arrives middle-base middle-meetingᵛ

    middleᵛ-is : middleᵛ ≡ω composeᵛ (B [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) r o still-arrives top-arrives middle-base middle-meetingᵛ
    middleᵛ-is = refl

  middle-stillᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → middleᵛ [ σ ]ᵛ refl ≡ω still-line [ _,Fᵛ_ {r = r} σ f ,Iᵛ finish ]ᵛ refl
  middle-stillᵛ σ f = transω (moved-terms σ middleᵛ-is) (transω (compose-first (B [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) r o still-arrives top-arrives middle-base middle-meetingᵛ σ f)
    (moved-terms (_,Fᵛ_ {r = r} σ f) (arrive-finishᵛ (B [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) still-line)))

  middle-movedᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (h : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → middleᵛ [ σ ]ᵛ refl ≡ω top-line [ _,Fᵛ_ {r = o} σ h ,Iᵛ finish ]ᵛ refl
  middle-movedᵛ σ h = transω (moved-terms σ middleᵛ-is) (transω (compose-second (B [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) r o still-arrives top-arrives middle-base middle-meetingᵛ σ h)
    (moved-terms (_,Fᵛ_ {r = o} σ h) (arrive-finishᵛ (B [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) top-line)))
