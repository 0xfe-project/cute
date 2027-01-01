module Terms.GluedOrigins where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Syntax.Kan
open import Terms.Ways
open import Syntax.GluedCompositions using (at-top; unglue-top)
open import Terms.Equivalences
open import Terms.Gluing
open import Syntax.Glued
open import Terms.GluedLine
open import Terms.Agreeing
open import Terms.GluedMove

-- The elements of the type on the face at the finish that are known before it is computed:
-- the given element where the line stays the same, and the carried element where the face is reached on the whole line
module Origins {Γ : Con} {i : Nat} (g : Gluing (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Glued g) r) (t : Tm Γ (Glued (g [ ⟨ start ⟩I ]ᴳ))) where
  open Glued-line g r c t

  module _ {Δ : Con} (σ : Sub Δ Γ) (f : face g [ σ ,I finish ]I ≡ finish) where
    here : r [ σ ]I ≡ finish → Tm Δ (Glued (g [ σ ,I finish ]ᴳ))
    here a = t [ σ ] unchanged-glued g r c σ a finish start

    opaque
     stayed : r [ σ ]I ≡ finish → Tm Δ (on g [ (σ ,I finish) ,F f ]T)
     stayed a = at-top (g [ σ ,I finish ]ᴳ) f (here a)

     moved : o [ σ ]I ≡ finish → Tm Δ (on g [ (σ ,I finish) ,F f ]T)
     moved b = top-way [ (_,F_ {r = o} σ b) ,I finish ] refl

    opaque
     unfolding stayed

     stayed-image : (a : r [ σ ]I ≡ finish) → call {T = on g [ (σ ,I finish) ,F f ]T} {B [ σ ,I finish ]T} (map g [ (σ ,I finish) ,F f ] refl) (stayed a) ≡ middle [ σ ] refl
     stayed-image a = trans (unglue-top (g [ σ ,I finish ]ᴳ) f (here a)) (sym (middle-still σ a))

     moved-image : (b : o [ σ ]I ≡ finish) → call {T = on g [ (σ ,I finish) ,F f ]T} {B [ σ ,I finish ]T} (map g [ (σ ,I finish) ,F f ] refl) (moved b) ≡ middle [ σ ] refl
     moved-image b = sym (middle-moved σ b)

     origins-agree : (a : r [ σ ]I ≡ finish) (b : o [ σ ]I ≡ finish) → stayed a ≡ moved b
     origins-agree a b = sym (forth-stays T (r [ pF ]I) T-unchanging top-start ((_,F_ {r = o} σ b) ,I finish) a (top-equal (unchanged-glued g r c σ a finish start) f (everywhere-at (face g) σ b start)))

  opaque
    unfolding stayed

    stayed[] : ∀ {Δ Θ} (σ : Sub Δ Γ) (f : face g [ σ ,I finish ]I ≡ finish) (a : r [ σ ]I ≡ finish) (τ : Sub Θ Δ) → stayed σ f a [ τ ] refl ≡ stayed (σ ∘ τ) (cong (_[ τ ]I) f) (cong (_[ τ ]I) a)
    stayed[] σ f a τ = refl

    moved[] : ∀ {Δ Θ} (σ : Sub Δ Γ) (f : face g [ σ ,I finish ]I ≡ finish) (b : o [ σ ]I ≡ finish) (τ : Sub Θ Δ) → moved σ f b [ τ ] refl ≡ moved (σ ∘ τ) (cong (_[ τ ]I) f) (cong (_[ τ ]I) b)
    moved[] σ f b τ = refl

  -- The two on the faces where they are known
  stayed-on : Tm (Γ ▷F face g₁ ▷F r [ pF ]I) (on g₁ [ pF ]T)
  stayed-on = stayed (pF ∘ pF) (cong (_[ pF ]I) on-face) on-face

  moved-on : Tm (Γ ▷F face g₁ ▷F o [ pF ]I) (on g₁ [ pF ]T)
  moved-on = moved (pF ∘ pF) (cong (_[ pF ]I) on-face) on-face

  origins-fit : Fit g₁ middle r o stayed-on moved-on
  origins-fit = fit (stayed-image (pF ∘ pF) (cong (_[ pF ]I) on-face) on-face) (moved-image (pF ∘ pF) (cong (_[ pF ]I) on-face) on-face)
    (agreeing λ σ a b → trans (stayed[] (pF ∘ pF) (cong (_[ pF ]I) on-face) on-face (_,F_ {r = r [ pF ]I} σ a))
      (trans (origins-agree (pF ∘ σ) (cong (_[ σ ]I) on-face) a b) (sym (moved[] (pF ∘ pF) (cong (_[ pF ]I) on-face) on-face (_,F_ {r = o [ pF ]I} σ b)))))
