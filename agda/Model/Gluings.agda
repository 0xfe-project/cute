open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W
import Model.Places as R
import Model.Faces as E
import Model.Functions as F
import Model.Pairs as Q
import Model.Paths as H
import Model.Numbers as N
import Model.Transport as T
import Model.Compositions as C
import Model.Universes as Z

module Model.Gluings (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) (P : R.Places S K L) (F : E.Faces S K L P) (O : F.Functions S K L) (Q : Q.Pairs S K L) (H : H.Paths S K L)
  (M : N.Numbers S K L) (T : T.Transport S K L P F) (C : C.Compositions S K L P F M) (Z : Z.Universes S K L) where

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (C)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Terms.EndFaces
open import Terms.Carrying
open import Terms.Equivalences
open import Terms.Gluing
open import Syntax.Glued
open import Syntax.Kan
open Sorts S
open V S hiding (t; u; x; y; z; n; r; δ; ν)
open Substitutions K
open W S K
open Contexts L
open import Model.Lifting S K L
open R S K L
open Places P
open E S K L P
open Faces F
open F S K L
open Functions O
open T S K L P F
open Transport T
open C S K L P F M
open Compositions C
open Z S K L
open Universes Z
open import Model.Equivalences S K L O Q H

opaque
  unfolding turned

  turnedᴹ : {Γᴹ : Conᴹ Γ} {k : Int Γ} → Intᴹ Γᴹ k → Intᴹ Γᴹ (turned k)
  turnedᴹ = oppositeᴹ

-- Where sides finish, and the line from there back to where they start
Ends : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} → Intᴹ Γᴹ r → Intᴹ (Γᴹ ▷Iᴹ) s → Prop
Ends rᴹ sᴹ = sᴹ [ pFᴹ {rᴹ = rᴹ} ,Iᴹ finishᴹ ]Iᴹ is-place finishᴹ

Backs : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} → Intᴹ Γᴹ r → Intᴹ (Γᴹ ▷Iᴹ) s → Prop
Backs rᴹ sᴹ = sᴹ [ (pFᴹ {rᴹ = rᴹ} ∘ᴹ pIᴹ) ,Iᴹ turnedᴹ qIᴹ ]Iᴹ is-place finishᴹ

sides-endᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) {c : s ≡ r [ pI ]I} → Ends rᴹ sᴹ → Subᴹ (Γᴹ ▷Fᴹ rᴹ) (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (sides-end {r = r} {s} c)
sides-endᴹ rᴹ sᴹ k = (pFᴹ ,Iᴹ finishᴹ) ,Fᴹ k

sides-backᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) {c : s ≡ r [ pI ]I} → Backs rᴹ sᴹ → Subᴹ (Γᴹ ▷Fᴹ rᴹ ▷Iᴹ) (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (sides-back {r = r} {s} c)
sides-backᴹ rᴹ sᴹ k = ((pFᴹ ∘ᴹ pIᴹ) ,Iᴹ turnedᴹ qIᴹ) ,Fᴹ k

-- Carrying elements along a line of types, as a function
NowhereChanging : {Γᴹ : Conᴹ Γ} {L : Ty (Γ ▷I) i} → Tyᴹ (Γᴹ ▷Iᴹ) i L → Prop
NowhereChanging Lᴹ = Unchangingᴹ (Lᴹ [ upI (pᴹ {Aᴹ = Lᴹ [ oneI startᴹ ]Tᴹ}) ]Tᴹ) startᴹ

Goes : {Γᴹ : Conᴹ Γ} {L : Ty (Γ ▷I) i} {B : Ty Γ i} → Tyᴹ (Γᴹ ▷Iᴹ) i L → Tyᴹ Γᴹ i B → Prop
Goes Lᴹ Bᴹ = Bᴹ [ pᴹ {Aᴹ = Lᴹ [ oneI startᴹ ]Tᴹ} ]Tᴹ is Lᴹ [ upI (pᴹ {Aᴹ = Lᴹ [ oneI startᴹ ]Tᴹ}) ]Tᴹ [ oneI finishᴹ ]Tᴹ

Comes : {Γᴹ : Conᴹ Γ} {L : Ty (Γ ▷I) i} → Tyᴹ (Γᴹ ▷Iᴹ) i L → Prop
Comes Lᴹ = Lᴹ [ upI (pᴹ {Aᴹ = Lᴹ [ oneI startᴹ ]Tᴹ}) ]Tᴹ [ oneI startᴹ ]Tᴹ is Lᴹ [ oneI startᴹ ]Tᴹ [ pᴹ ]Tᴹ

opaque
  unfolding along-map

  along-mapᴹ : {Γᴹ : Conᴹ Γ} {L : Ty (Γ ▷I) i} {B D : Ty Γ i} (Lᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i L) (Bᴹ : Tyᴹ Γᴹ i B) {Dᴹ : Tyᴹ Γᴹ i D} → NowhereChanging Lᴹ → Goes Lᴹ Bᴹ → Comes Lᴹ →
    (b : Bᴹ is Lᴹ [ oneI finishᴹ ]Tᴹ) (d : Dᴹ is Arrowᴹ (Lᴹ [ oneI startᴹ ]Tᴹ) Bᴹ) → Tmᴹ Γᴹ Dᴹ (along-map L {B} (fstω b) (fstω d))
  along-mapᴹ Lᴹ Bᴹ c g h b d = lamᴹ {Aᴹ = Lᴹ [ oneI startᴹ ]Tᴹ} {Bᴹ [ pᴹ ]Tᴹ} (transpᴹ (Lᴹ [ upI pᴹ ]Tᴹ) startᴹ c (qᴹ h) g) d

-- A gluing in the model, for every gluing in the language
data Sourceᴹ {Γ : Con} {i : Nat} (Γᴹ : Conᴹ Γ) : Source Γ i → Setω where
  givenᴹ : {r : Int Γ} {A : Ty (Γ ▷F r) i} {B : Ty Γ i} {e : Tm (Γ ▷F r) (Equivalence A (B [ pF ]T))} (rᴹ : Intᴹ Γᴹ r) (Aᴹ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A) (Bᴹ : Tyᴹ Γᴹ i B) →
    Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Equivalenceᴹ Aᴹ (Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) e → Sourceᴹ Γᴹ (given r A B e)
  composedᴹ : {r : Int Γ} {s : Int (Γ ▷I)} {A : Ty (Γ ▷I ▷F s) i} {B : Ty Γ i} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ) (Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A) (Bᴹ : Tyᴹ Γᴹ i B)
    (k : Starts rᴹ sᴹ) (b : Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴹ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) → Sourceᴹ Γᴹ (composed r {s} (fstω c) A B (fstω b))

data Givesᴹ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} : {x : Source Γ i} → Sourceᴹ Γᴹ x → {r : Int Γ} {A : Ty (Γ ▷F r) i} {B : Ty Γ i} {m : Tm (Γ ▷F r) (Arrow A (B [ pF ]T))}
  (rᴹ : Intᴹ Γᴹ r) (Aᴹ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A) (Bᴹ : Tyᴹ Γᴹ i B) → Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Arrowᴹ Aᴹ (Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) m → Propω where
  gives-givenᴹ : ∀ {r A B e} {rᴹ : Intᴹ Γᴹ r} {Aᴹ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A} {Bᴹ : Tyᴹ Γᴹ i B} {eᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Equivalenceᴹ Aᴹ (Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) e} →
    Givesᴹ (givenᴹ rᴹ Aᴹ Bᴹ eᴹ) rᴹ Aᴹ Bᴹ (map-ofᴹ {Tᴹ = Aᴹ} {Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ} eᴹ)
  gives-composedᴹ : ∀ {r s A B} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s} {c : OnLine rᴹ sᴹ} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A} {Bᴹ : Tyᴹ Γᴹ i B} {k : Starts rᴹ sᴹ}
    {b : Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴹ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ} (n : Ends rᴹ sᴹ) (o : Backs rᴹ sᴹ) →
    let Lᴹ = Aᴹ [ sides-backᴹ rᴹ sᴹ {fstω c} o ]Tᴹ ; B' = Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ ; A' = Aᴹ [ sides-endᴹ rᴹ sᴹ {fstω c} n ]Tᴹ in
    (v : NowhereChanging Lᴹ) (g : Goes Lᴹ B') (h : Comes Lᴹ) (b' : B' is Lᴹ [ oneI finishᴹ ]Tᴹ) (d : Arrowᴹ A' B' is Arrowᴹ (Lᴹ [ oneI startᴹ ]Tᴹ) B') →
    Givesᴹ (composedᴹ rᴹ sᴹ c Aᴹ Bᴹ k b) rᴹ A' Bᴹ (along-mapᴹ Lᴹ B' v g h b' d)

record Gluingᴹ {Γ : Con} {i : Nat} (Γᴹ : Conᴹ Γ) (g : Gluing Γ i) : Setω where
  constructor gluingᴹ
  field
    sourceᴹ : Sourceᴹ Γᴹ (source g)
    faceᴹ : Intᴹ Γᴹ (face g)
    onᴹ : Tyᴹ (Γᴹ ▷Fᴹ faceᴹ) i (on g)
    underᴹ : Tyᴹ Γᴹ i (under g)
    mapᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ) (Arrowᴹ onᴹ (underᴹ [ pFᴹ {rᴹ = faceᴹ} ]Tᴹ)) (map g)
    givesᴹ : Givesᴹ sourceᴹ faceᴹ onᴹ underᴹ mapᴹ
open Gluingᴹ public

-- What a gluing in the model becomes when variables are replaced
data MovedSource {Γ Δ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) : {x : Source Γ i} → Sourceᴹ Γᴹ x → Sourceᴹ Δᴹ (x [ σ ]ˢ) → Propω where
  moved-given : ∀ {r A B e} {rᴹ : Intᴹ Γᴹ r} {Aᴹ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A} {Bᴹ : Tyᴹ Γᴹ i B} {eᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Equivalenceᴹ Aᴹ (Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) e} (k : Keeps rᴹ σᴹ)
    (v : Equivalenceᴹ (Aᴹ [ upF {rᴹ = rᴹ} σᴹ k ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ) is Equivalenceᴹ Aᴹ (Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ) [ upF {rᴹ = rᴹ} σᴹ k ]Tᴹ) →
    MovedSource σᴹ (givenᴹ rᴹ Aᴹ Bᴹ eᴹ) (givenᴹ (rᴹ [ σᴹ ]Iᴹ) (Aᴹ [ upF {rᴹ = rᴹ} σᴹ k ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) (eᴹ [ upF {rᴹ = rᴹ} σᴹ k ]ᴹ v))
  moved-composed : ∀ {r s A B} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s} {c : OnLine rᴹ sᴹ} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) i A} {Bᴹ : Tyᴹ Γᴹ i B} {k : Starts rᴹ sᴹ}
    {b : Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴹ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ} (l : Keeps sᴹ (upI σᴹ)) (c' : OnLine (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ)) (k' : Starts (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ))
    (b' : Bᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ is Aᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]Tᴹ [ sides-startᴹ (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) {fstω c'} k' ]Tᴹ) →
    MovedSource σᴹ (composedᴹ rᴹ sᴹ c Aᴹ Bᴹ k b) (composedᴹ (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) c' (Aᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) k' b')

data Moved {Γ Δ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) : Gluingᴹ Δᴹ (g [ σ ]ᴳ) → Propω where
  moved : ∀ {xᴹ} (x : MovedSource σᴹ (sourceᴹ gᴹ) xᴹ) (k : Keeps (faceᴹ gᴹ) σᴹ)
    (v : Arrowᴹ (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ) is Arrowᴹ (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ)
    (h : Givesᴹ xᴹ (faceᴹ gᴹ [ σᴹ ]Iᴹ) (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ) (mapᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]ᴹ v)) →
    Moved σᴹ gᴹ (gluingᴹ xᴹ (faceᴹ gᴹ [ σᴹ ]Iᴹ) (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ) (mapᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]ᴹ v) h)

-- Two terms of one type with the same value
Same : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) {t u : Tm Γ A} → Tmᴹ Γᴹ Aᴹ t → Tmᴹ Γᴹ Aᴹ u → Prop
Same {Γ = Γ} {Γᴹ = Γᴹ} {A} Aᴹ tᴹ uᴹ = _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)} (_ , tᴹ) (_ , uᴹ)

Fitsᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} → Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t → Tmᴹ Γᴹ (underᴹ gᴹ) b → Prop
Fitsᴹ gᴹ tᴹ bᴹ = Same (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (callᴹ {Tᴹ = onᴹ gᴹ} {underᴹ gᴹ [ pFᴹ ]Tᴹ} (mapᴹ gᴹ) tᴹ refl) (bᴹ [ pFᴹ ]ᴹ refl)

Reached : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} → Gluingᴹ Γᴹ g → Prop
Reached gᴹ = faceᴹ gᴹ [ idᴹ ]Iᴹ is-place finishᴹ

record GluedTypes : Setω₁ where
  field
    Gluedᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} → Gluingᴹ Γᴹ g → Tyᴹ Γᴹ i (Glued g)
    Glued[]ᴹ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {g : Gluing Γ i} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {gᴹ : Gluingᴹ Γᴹ g} {hᴹ : Gluingᴹ Δᴹ (g [ σ ]ᴳ)} → Moved σᴹ gᴹ hᴹ → Gluedᴹ gᴹ [ σᴹ ]Tᴹ ≡ω Gluedᴹ hᴹ
    Glued-reachedᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) (f : Reached gᴹ) → Gluedᴹ gᴹ is onᴹ gᴹ [ _,Fᴹ_ {rᴹ = faceᴹ gᴹ} idᴹ f ]Tᴹ

    unglueᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X D : Ty Γ i} {Xᴹ : Tyᴹ Γᴹ i X} {Dᴹ : Tyᴹ Γᴹ i D} {t : Tm Γ X} → Tmᴹ Γᴹ Xᴹ t → (e : Xᴹ is Gluedᴹ gᴹ) (d : Dᴹ is underᴹ gᴹ) →
      Tmᴹ Γᴹ Dᴹ (unglue {g = g} t (fstω e) (fstω d))
    unglue[]ᴹ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {g : Gluing Γ i} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {gᴹ : Gluingᴹ Γᴹ g} {hᴹ : Gluingᴹ Δᴹ (g [ σ ]ᴳ)} (m : Moved σᴹ gᴹ hᴹ)
      {X D : Ty Γ i} {Y : Ty Δ i} {Xᴹ : Tyᴹ Γᴹ i X} {Dᴹ : Tyᴹ Γᴹ i D} {Yᴹ : Tyᴹ Δᴹ i Y} {t : Tm Γ X} {tᴹ : Tmᴹ Γᴹ Xᴹ t} (e : Xᴹ is Gluedᴹ gᴹ) (d : Dᴹ is underᴹ gᴹ) (e' : Yᴹ is Dᴹ [ σᴹ ]Tᴹ)
      (e'' : Xᴹ [ σᴹ ]Tᴹ is Gluedᴹ hᴹ) (d' : Yᴹ is underᴹ hᴹ) → unglueᴹ gᴹ tᴹ e d [ σᴹ ]ᴹ e' ≡ω unglueᴹ hᴹ (tᴹ [ σᴹ ]ᴹ refl) e'' d'

    glueᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X : Ty Γ i} {Xᴹ : Tyᴹ Γᴹ i X} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)}
      (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fitsᴹ gᴹ tᴹ bᴹ) (e : Xᴹ is Gluedᴹ gᴹ) → Tmᴹ Γᴹ Xᴹ (glue {g = g} t b (fstω h) (fstω e))
    glue[]ᴹ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {g : Gluing Γ i} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {gᴹ : Gluingᴹ Γᴹ g} {xᴹ : Sourceᴹ Δᴹ (source g [ σ ]ˢ)} (x : MovedSource σᴹ (sourceᴹ gᴹ) xᴹ) (k : Keeps (faceᴹ gᴹ) σᴹ)
      (v : Arrowᴹ (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ) is Arrowᴹ (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ)
      (q : Givesᴹ xᴹ (faceᴹ gᴹ [ σᴹ ]Iᴹ) (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ) (mapᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]ᴹ v)) →
      let hᴹ = gluingᴹ xᴹ (faceᴹ gᴹ [ σᴹ ]Iᴹ) (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ) (mapᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]ᴹ v) q in
      {X : Ty Γ i} {Y : Ty Δ i} {Xᴹ : Tyᴹ Γᴹ i X} {Yᴹ : Tyᴹ Δᴹ i Y} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} {tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t} {bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b}
      (h : Fitsᴹ gᴹ tᴹ bᴹ) (e : Xᴹ is Gluedᴹ gᴹ) (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ) (h' : Fitsᴹ hᴹ (tᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]ᴹ refl) (bᴹ [ σᴹ ]ᴹ refl)) (e'' : Yᴹ is Gluedᴹ hᴹ) →
      glueᴹ gᴹ tᴹ bᴹ h e [ σᴹ ]ᴹ e' ≡ω glueᴹ hᴹ (tᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]ᴹ refl) (bᴹ [ σᴹ ]ᴹ refl) h' e''
    unglue-glueᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X D : Ty Γ i} {Xᴹ : Tyᴹ Γᴹ i X} {Dᴹ : Tyᴹ Γᴹ i D} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)}
      (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fitsᴹ gᴹ tᴹ bᴹ) (e e' : Xᴹ is Gluedᴹ gᴹ) (d : Dᴹ is underᴹ gᴹ) (d' : Dᴹ is underᴹ gᴹ [ idᴹ ]Tᴹ) →
      unglueᴹ gᴹ (glueᴹ gᴹ tᴹ bᴹ h e) e' d ≡ω bᴹ [ idᴹ ]ᴹ d'
    glue-reachedᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b)
      (h : Fitsᴹ gᴹ tᴹ bᴹ) (f : Reached gᴹ) → Same (Gluedᴹ gᴹ) (glueᴹ gᴹ tᴹ bᴹ h refl) (tᴹ [ _,Fᴹ_ {rᴹ = faceᴹ gᴹ} idᴹ f ]ᴹ Glued-reachedᴹ gᴹ f)
    unglue-reachedᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm Γ (Glued g)} (tᴹ : Tmᴹ Γᴹ (Gluedᴹ gᴹ) t) (e : onᴹ gᴹ is Gluedᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) →
      Fitsᴹ gᴹ (tᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]ᴹ e) (unglueᴹ gᴹ tᴹ refl refl)
    glue-unglueᴹ : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm Γ (Glued g)} (tᴹ : Tmᴹ Γᴹ (Gluedᴹ gᴹ) t) (e : onᴹ gᴹ is Gluedᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) →
      Same (Gluedᴹ gᴹ) (glueᴹ gᴹ (tᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]ᴹ e) (unglueᴹ gᴹ tᴹ refl refl) (unglue-reachedᴹ gᴹ tᴹ e) refl) tᴹ

  -- Nothing happens to types that are carried along a universe, and a composition of types is a glued type.
  field
    transp-Uᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {t : Tm Γ (U i)} {D : Ty Γ (suc i)} {Dᴹ : Tyᴹ Γᴹ (suc i) D} (rᴹ : Intᴹ Γᴹ r) (c : Unchangingᴹ (Uᴹ {Γᴹ = Γᴹ ▷Iᴹ} i) rᴹ) (a : Uᴹ i [ oneI startᴹ ]Tᴹ is Uᴹ i [ idᴹ ]Tᴹ)
      (tᴹ : Tmᴹ Γᴹ (Uᴹ i) t) (d : Dᴹ is Uᴹ i [ oneI finishᴹ ]Tᴹ) (d' : Dᴹ is Uᴹ i [ idᴹ ]Tᴹ) → Same Dᴹ (transpᴹ (Uᴹ i) rᴹ c (tᴹ [ idᴹ ]ᴹ a) d) (tᴹ [ idᴹ ]ᴹ d')
    comp-Uᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {A : Tm (Γ ▷I ▷F s) (U i)} {B : Tm Γ (U i)} {X : Ty Γ (suc i)} {Xᴹ : Tyᴹ Γᴹ (suc i) X} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : OnLine rᴹ sᴹ)
      (Aᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Uᴹ i [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) A) (Bᴹ : Tmᴹ Γᴹ (Uᴹ i) B) (k : Starts rᴹ sᴹ) (m : Aside (Uᴹ i) rᴹ sᴹ {fstω c} k) (b : Meets (Uᴹ i) rᴹ sᴹ (fstω c) Aᴹ Bᴹ k m) (e : Xᴹ is Uᴹ i)
      (w : Uᴹ i is Uᴹ i [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ [ idᴹ ]Tᴹ) → let A' = Elᴹ (Aᴹ [ idᴹ ]ᴹ w) ; B' = Elᴹ Bᴹ in
      (b' : B' [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is A' [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) (n : Ends rᴹ sᴹ)
      {hᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Arrowᴹ (A' [ sides-endᴹ rᴹ sᴹ {fstω c} n ]Tᴹ) (B' [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) (back-map r {s} (fstω c) (El (A [ id ] fstω w)) (El B) (fstω b'))}
      (g : Givesᴹ (composedᴹ rᴹ sᴹ c A' B' k b') rᴹ (A' [ sides-endᴹ rᴹ sᴹ {fstω c} n ]Tᴹ) B' hᴹ) →
      Same Xᴹ (compᴹ {Aᴹ = Uᴹ i} {Xᴹ} {rᴹ} {sᴹ} c Aᴹ Bᴹ k m b e) (codeᴹ (Gluedᴹ {g = composed-by r {s} (fstω c) (El (A [ id ] fstω w)) (El B) (fstω b')} (gluingᴹ (composedᴹ rᴹ sᴹ c A' B' k b') rᴹ (A' [ sides-endᴹ rᴹ sᴹ {fstω c} n ]Tᴹ) B' hᴹ g)) e)
