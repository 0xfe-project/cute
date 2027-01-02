module Valued.Moves (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Faces Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.KanReached Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables

record Whole-kan (Γ : Whole-con) (i : Nat) : Setω where
  constructor both
  field
    syn : Ty (Whole-con.syn Γ) i
    val : Tyᴷ (Whole-con.val Γ) i syn

-- Types together with how their elements are carried along lines and how sides are composed in them
opaque
  unfolding Conᵛ

  Kan : Conᵛ → Nat → Setω
  Kan = Whole-kan

opaque
  unfolding Kan _[_]ᵛᵀ

  type-of : Kan Γᵛ i → Tyᵛ Γᵛ i
  type-of A = both (Whole-kan.syn A) (raw (Whole-kan.val A))

  _[_]ᴷᵛ : Kan Γᵛ i → Subᵛ Δᵛ Γᵛ → Kan Δᵛ i
  A [ σ ]ᴷᵛ = both (Whole-kan.syn A [ Whole-sub.syn σ ]T) (Whole-kan.val A [ Whole-sub.val σ ]ᴷ)

  type-[] : {A : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → type-of (A [ σ ]ᴷᵛ) ≡ω type-of A [ σ ]ᵛᵀ
  type-[] = refl
  [id]ᴷᵛ : {A : Kan Γᵛ i} → A [ idᵛ ]ᴷᵛ ≡ω A
  [id]ᴷᵛ = refl
  [∘]ᴷᵛ : {A : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} {δ : Subᵛ Θᵛ Δᵛ} → A [ σ ]ᴷᵛ [ δ ]ᴷᵛ ≡ω A [ σ ∘ᵛ δ ]ᴷᵛ
  [∘]ᴷᵛ = refl
{-# REWRITE type-[] [id]ᴷᵛ [∘]ᴷᵛ #-}

-- The line of types A stays the same where r is reached.
Unchangingᵛ : Kan (Γᵛ ▷Iᵛ) i → Int ⌊ Γᵛ ⌋ → Prop
Unchangingᵛ A r = A [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ ≡ω A [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start ]ᴷᵛ

moved-types : {A : Kan (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} → Unchangingᵛ A r → (σ : Subᵛ Δᵛ Γᵛ) → Unchangingᵛ (A [ σ ↑Iᵛ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I)
moved-types c σ = congω (_[ (σ ↑Fᵛ) ↑Iᵛ ]ᴷᵛ) c

-- Terms of equal types
to-type : {A B : Kan Γᵛ i} → B ≡ω A → type-of B ≡ω type-of A
to-type refl = refl

unchangedᵛ : {A : Kan (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} → Unchangingᵛ A r → r ≡ finish → type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ
unchangedᵛ {A = A} {r} c f = to-type {A = A [ ⟨ start ⟩Iᵛ ]ᴷᵛ} {A [ ⟨ finish ⟩Iᵛ ]ᴷᵛ} (congω (_[ (_,Fᵛ_ {r = r} idᵛ f) ,Iᵛ finish ]ᴷᵛ) c)

syn-unchanging : {A : Kan (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} → Unchangingᵛ A r → Unchanging ⌊ type-of A ⌋ᵀ r
syn-unchanging {A = A} {r} c = same-types (to-type {A = A [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start ]ᴷᵛ} {A [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ} c)

val-stays : {Γ : Whole-con} {A : Whole-kan (both (Whole-con.syn Γ ▷I) (Whole-con.val Γ ▷Iᴹ)) i} {r : Int (Whole-con.syn Γ)} →
  _≡ω_ {A = Whole-kan (both (Whole-con.syn Γ ▷F r ▷I) (faceᶜ (Whole-con.val Γ) r ▷Iᴹ)) i}
    (both _ (Whole-kan.val A [ upI (outᶜ {r = r}) ]ᴷ)) (both _ (Whole-kan.val A [ (outᶜ {r = r} ∘ᴹ pIᴹ) ,Iᴹ startᴹ ]ᴷ)) → Stays (Whole-kan.val A) r
val-stays {i = i} {Γ} {A} {r} e = stays-equal (Whole-kan.val A) r (parts e)
  where
  parts : {X Y : Whole-kan (both (Whole-con.syn Γ ▷F r ▷I) (faceᶜ (Whole-con.val Γ) r ▷Iᴹ)) i} → X ≡ω Y → _≡ω_ {A = Σω (Ty (Whole-con.syn Γ ▷F r ▷I) i) (Tyᴷ _ i)} (_ , Whole-kan.val X) (_ , Whole-kan.val Y)
  parts refl = refl

opaque
  unfolding type-of pFᵛ

  transpᵛ : (A : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) → Unchangingᵛ A r → Tmᵛ Γᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → {D : Tyᵛ Γᵛ i} → D ≡ω type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ → Tmᵛ Γᵛ D
  transpᵛ A r c t {D} d = both (transp (Whole-kan.syn A) r (syn-unchanging {A = A} {r} c) (Whole-tm.syn t) (same-types d))
    (retype {Aᴹ = raw (Whole-kan.val A) [ oneI finishᴹ ]ᶜ} {Whole-ty.val D} (is-type d) (transpᶜ (Whole-kan.val A) r (syn-unchanging {A = A} {r} c) (val-stays {A = A} {r} c) (Whole-tm.val t)))

  syn-transp : {A : Kan (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} {c : Unchangingᵛ A r} {t : Tmᵛ Γᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {D : Tyᵛ Γᵛ i} {d : D ≡ω type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} →
    ⌊ transpᵛ A r c t d ⌋ᵗ ≡ transp ⌊ type-of A ⌋ᵀ r (syn-unchanging {A = A} {r} c) ⌊ t ⌋ᵗ (same-types d)
  syn-transp = refl
  transp[]ᵛ : {A : Kan (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} {c : Unchangingᵛ A r} {t : Tmᵛ Γᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {D : Tyᵛ Γᵛ i} {d : D ≡ω type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ}
    {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e : X ≡ω D [ σ ]ᵛᵀ} →
    transpᵛ A r c t d [ σ ]ᵛ e ≡ω transpᵛ (A [ σ ↑Iᵛ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = A} c σ) (t [ σ ]ᵛ refl) (throughᵛ (type-of A) ⟨ finish ⟩Iᵛ σ e d)
  transp[]ᵛ {d = refl} {e = refl} = refl
{-# REWRITE syn-transp transp[]ᵛ #-}

whole-tm : {Γ : Whole-con} {A : Whole-ty Γ i} {t u : Tm (Whole-con.syn Γ) (Whole-ty.syn A)} {tᴹ : Tmᴹ (Whole-con.val Γ) (Whole-ty.val A) t} {uᴹ : Tmᴹ (Whole-con.val Γ) (Whole-ty.val A) u} →
  _≡ω_ {A = Σω (Tm (Whole-con.syn Γ) (Whole-ty.syn A)) (Tmᴹ (Whole-con.val Γ) (Whole-ty.val A))} (t , tᴹ) (u , uᴹ) → _≡ω_ {A = Whole-tm Γ A} (both t tᴹ) (both u uᴹ)
whole-tm refl = refl

transpᶜ-same : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴷ (Γᴹ ▷Iᴹ) i A) (r : Int Γ) (c : Unchanging A r) (h : Stays Aᴷ r) {t : Tm Γ (A [ ⟨ start ⟩I ]T)} (tᴹ : Tmᴹ Γᴹ (raw Aᴷ [ oneI startᴹ ]ᶜ) t) →
  r ≡ finish → (e : raw Aᴷ [ oneI finishᴹ ]ᶜ is raw Aᴷ [ oneI startᴹ ]ᶜ) →
  _≡ω_ {A = Σω (Tm Γ (A [ ⟨ finish ⟩I ]T)) (Tmᴹ Γᴹ (raw Aᴷ [ oneI finishᴹ ]ᶜ))} (_ , transpᶜ Aᴷ r c h tᴹ) (_ , retype {Aᴹ = raw Aᴷ [ oneI startᴹ ]ᶜ} {raw Aᴷ [ oneI finishᴹ ]ᶜ} e tᴹ)
transpᶜ-same {A = A} Aᴷ r c h {t} tᴹ f e = tm-same {Aᴹ = raw Aᴷ [ oneI finishᴹ ]ᶜ} _ _ (transp-reached {A = A} {c = c} f) λ Ψ γ x →
  trans (transpᶜ-reached Aᴷ r c h tᴹ Ψ γ x (cong (_[ γ ]I) f) (kinds-same {Aᴹ = raw Aᴷ [ oneI startᴹ ]ᶜ} {raw Aᴷ [ oneI finishᴹ ]ᶜ} e x))
    (sym (valued-cast {Aᴹ = raw Aᴷ [ oneI startᴹ ]ᶜ} {raw Aᴷ [ oneI finishᴹ ]ᶜ} e Ψ γ x _ _))

opaque
  unfolding transpᵛ

  -- Where the face is reached, nothing happens to the element.
  transp-reachedᵛ : {A : Kan (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} {c : Unchangingᵛ A r} {t : Tmᵛ Γᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {D : Tyᵛ Γᵛ i} {d : D ≡ω type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (f : r ≡ finish) →
    transpᵛ A r c t d ≡ω t [ idᵛ ]ᵛ transω d (unchangedᵛ {A = A} c f)
  transp-reachedᵛ {A = A} {r} {c} {t} {d = refl} f = whole-tm (transpᶜ-same (Whole-kan.val A) r (syn-unchanging {A = A} {r} c) (val-stays {A = A} {r} c) (Whole-tm.val t) f (is-type (unchangedᵛ {A = A} c f)))
