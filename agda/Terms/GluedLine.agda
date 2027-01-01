module Terms.GluedLine where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Syntax.Kan
open import Terms.TypesEqual
open import Terms.Ways
open import Syntax.GluedCompositions using (at-top; unglue-top)
open import Terms.Equivalences using (call)
open import Terms.Gluing
open import Syntax.Glued

-- The type and the map on the face, where the face is reached
top-of : (g : Gluing Γ i) → face g ≡ finish → Ty Γ i
top-of g f = on g [ _,F_ {r = face g} id f ]T

-- Where the type given by the line of gluings g stays the same, it is the same at any two places of the line.
unchanged-glued : (g : Gluing (Γ ▷I) i) (r : Int Γ) → Unchanging (Glued g) r → (σ : Sub Δ Γ) → r [ σ ]I ≡ finish → (j k : Int Δ) → Glued (g [ σ ,I j ]ᴳ) ≡ Glued (g [ σ ,I k ]ᴳ)
unchanged-glued g r c σ f j k = trans (cong (_[ (σ ,F f) ,I j ]T) c) (sym (cong (_[ (σ ,F f) ,I k ]T) c))

-- Glued types that are equal have equal types on the face, where both faces are reached.
top-equal : {g h : Gluing Γ i} → Glued g ≡ Glued h → (f : face g ≡ finish) (f' : face h ≡ finish) → top-of g f ≡ top-of h f'
top-equal {g = g} {h} e f f' = trans (sym (Glued-reached g f)) (trans e (Glued-reached h f'))

-- An element of a glued type, carried along a line of gluings
module Glued-line {Γ : Con} {i : Nat} (g : Gluing (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Glued g) r) (t : Tm Γ (Glued (g [ ⟨ start ⟩I ]ᴳ))) where
  B : Ty (Γ ▷I) i
  B = under g

  g₁ : Gluing Γ i
  g₁ = g [ ⟨ finish ⟩I ]ᴳ

  -- Where the face is reached on the whole line, the element is carried in the types given there.
  o : Int Γ
  o = always (face g)

  whole-face : Sub (Γ ▷F o ▷I) (Γ ▷I ▷F face g)
  whole-face = (pF ↑I) ,F everywhere (face g)

  T : Ty (Γ ▷F o ▷I) i
  T = on g [ whole-face ]T

  T-unchanging : Unchanging T (r [ pF ]I)
  T-unchanging = top-equal (unchanged-glued g r c (pF ∘ pF ∘ pI) (cong (_[ pI ]I) on-face) qI start) (cong (_[ pF ↑I ]I) (everywhere (face g))) (cong (_[ (pF ∘ pI) ,I start ]I) (everywhere (face g)))

  top-start : Tm (Γ ▷F o) (T [ ⟨ start ⟩I ]T)
  top-start = at-top (g [ ⟨ start ⟩I ∘ pF ]ᴳ) (everywhere-at (face g) pF on-face start) (t [ pF ] refl)

  top-way : Tm (Γ ▷F o ▷I) T
  top-way = forth T (r [ pF ]I) T-unchanging top-start

  below-start : Tm Γ (B [ ⟨ start ⟩I ]T)
  below-start = unglue {g = g [ ⟨ start ⟩I ]ᴳ} t refl refl

  -- Where the line stays the same, the given element is one of the glued type at every place, and the line below follows it.
  -- On the face it follows the way there.
  still-line : Tm (Γ ▷F r ▷I) (B [ pF ↑I ]T)
  still-line = unglue {g = g [ pF ↑I ]ᴳ} (t [ pF ∘ pI ] c) refl refl

  top-line : Tm (Γ ▷F o ▷I) (B [ pF ↑I ]T)
  top-line = call (map g [ whole-face ] refl) top-way

  lines-meet : ∀ {Δ} (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) (h : o [ σ ]I ≡ finish) → still-line [ (σ ,F f) ↑I ] refl ≡ top-line [ (_,F_ {r = o} σ h) ↑I ] refl
  lines-meet σ f h = trans (sym (unglue-top (g [ σ ↑I ]ᴳ) (everywhere-at (face g) (σ ∘ pI) (cong (_[ pI ]I) h) qI) (t [ σ ∘ pI ] unchanged-glued g r c (σ ∘ pI) (cong (_[ pI ]I) f) qI start)))
    (cong (call (map g [ whole-face ∘ ((_,F_ {r = o} σ h) ↑I) ] refl)) (sym (forth-stays T (r [ pF ]I) T-unchanging top-start ((_,F_ {r = o} σ h) ↑I) (cong (_[ pI ]I) f)
      (top-equal (unchanged-glued g r c (σ ∘ pI) (cong (_[ pI ]I) f) qI start) (everywhere-at (face g) (σ ∘ pI) (cong (_[ pI ]I) h) qI) (everywhere-at (face g) (σ ∘ pI) (cong (_[ pI ]I) h) start)))))

  still-arrives : Tm (Γ ▷F r ▷I) (B [ ⟨ finish ⟩I ∘ pF ∘ pI ]T)
  still-arrives = arrive (B [ pF ↑I ]T) still-line

  top-arrives : Tm (Γ ▷F o ▷I) (B [ ⟨ finish ⟩I ∘ pF ∘ pI ]T)
  top-arrives = arrive (B [ pF ↑I ]T) top-line

  arrivals-meet : ∀ {Δ} (σ : Sub Δ Γ) (k : Int Δ) (f : r [ σ ]I ≡ finish) (h : o [ σ ]I ≡ finish) → still-arrives [ (σ ,F f) ,I k ] refl ≡ top-arrives [ (_,F_ {r = o} σ h) ,I k ] refl
  arrivals-meet σ k f h = cong (λ (v : Tm (_ ▷I) (B [ σ ↑I ]T)) → arrive (B [ σ ↑I ]T) v [ ⟨ k ⟩I ] refl) {still-line [ (σ ,F f) ↑I ] refl} {top-line [ (_,F_ {r = o} σ h) ↑I ] refl} (lines-meet σ f h)

  middle-meeting : Meeting (B [ ⟨ finish ⟩I ]T) r o still-arrives top-arrives (transp B start (unchanging-nowhere {A = B}) below-start refl)
  middle-meeting = meeting refl (cong (λ v → transp (B [ pF ↑I ]T) start (unchanging-nowhere {A = B [ pF ↑I ]T}) v refl) (sym (unglue-top (g [ ⟨ start ⟩I ∘ pF ]ᴳ) (everywhere-at (face g) pF on-face start) (t [ pF ] refl))))
    arrivals-meet

  -- The element below at the finish, before it is changed on the face there
  opaque
   middle : Tm Γ (B [ ⟨ finish ⟩I ]T)
   middle = compose (B [ ⟨ finish ⟩I ]T) r o still-arrives top-arrives (transp B start (unchanging-nowhere {A = B}) below-start refl) middle-meeting

   middle-still : (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) → middle [ σ ] refl ≡ still-line [ (σ ,F f) ,I finish ] refl
   middle-still σ f = compose-first (B [ ⟨ finish ⟩I ]T) r o still-arrives top-arrives (transp B start (unchanging-nowhere {A = B}) below-start refl) middle-meeting σ f

   middle-moved : (σ : Sub Δ Γ) (h : o [ σ ]I ≡ finish) → middle [ σ ] refl ≡ top-line [ (_,F_ {r = o} σ h) ,I finish ] refl
   middle-moved σ h = compose-second (B [ ⟨ finish ⟩I ]T) r o still-arrives top-arrives (transp B start (unchanging-nowhere {A = B}) below-start refl) middle-meeting σ h
