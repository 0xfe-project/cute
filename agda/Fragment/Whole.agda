module Fragment.Whole where

open import Equality
open import Agda.Builtin.Nat using (Nat)
import Fragment.Contexts as F
import Fragment.Functions as F
import Fragment.Pairs as F
import Fragment.Paths as F
import Fragment.Places as F
import Fragment.Universes as F
import Fragment.Model.Substitutions as V
open import Fragment.Model.Sorts
open import Fragment.Induction
open import Syntax.Contexts
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Universes

record Context-in (Γ : F.Con) : Setω₁ where
  constructor in-whole
  field con : Con
open Context-in

record Substitution-in {Δ Γ : F.Con} (Δᴹ : Context-in Δ) (Γᴹ : Context-in Γ) (σ : F.Sub Δ Γ) : Setω where
  constructor in-whole
  field sub : Sub (con Δᴹ) (con Γᴹ)
open Substitution-in

record Type-in {Γ : F.Con} (Γᴹ : Context-in Γ) (i : Nat) (A : F.Ty Γ i) : Setω where
  constructor in-whole
  field ty : Ty (con Γᴹ) i
open Type-in

record Term-in {Γ : F.Con} {i : Nat} (Γᴹ : Context-in Γ) {A : F.Ty Γ i} (Aᴹ : Type-in Γᴹ i A) (t : F.Tm Γ A) : Setω where
  constructor in-whole
  field tm : Tm (con Γᴹ) (ty Aᴹ)
open Term-in

record Place-in {Γ : F.Con} (Γᴹ : Context-in Γ) (r : F.Int Γ) : Setω where
  constructor in-whole
  field int : Int (con Γᴹ)
open Place-in

sorts : Sorts
sorts = record { Conᴹ = Context-in ; Subᴹ = Substitution-in ; Tyᴹ = Type-in ; Tmᴹ = Term-in ; Intᴹ = Place-in }

open V sorts using (_is_)

types-same : {Γ : F.Con} {Γᴹ : Context-in Γ} {A B : F.Ty Γ i} {Aᴹ : Type-in Γᴹ i A} {Bᴹ : Type-in Γᴹ i B} → Bᴹ is Aᴹ → ty Bᴹ ≡ ty Aᴹ
types-same refl = refl

terms-same : {Γ : F.Con} {Γᴹ : Context-in Γ} {A : F.Ty Γ i} {Aᴹ : Type-in Γᴹ i A} {s t : F.Tm Γ A} {sᴹ : Term-in Γᴹ Aᴹ s} {tᴹ : Term-in Γᴹ Aᴹ t} →
  _≡ω_ {A = Σω (F.Tm Γ A) (Term-in Γᴹ Aᴹ)} (s , sᴹ) (t , tᴹ) → tm sᴹ ≡ tm tᴹ
terms-same refl = refl

together-sub : {Δ Γ : F.Con} {Δᴹ : Context-in Δ} {Γᴹ : Context-in Γ} {σ δ : F.Sub Δ Γ} {s d : Sub (con Δᴹ) (con Γᴹ)} → σ ≡ δ → s ≡ d →
  _≡ω_ {A = Σω (F.Sub Δ Γ) (Substitution-in Δᴹ Γᴹ)} (σ , in-whole s) (δ , in-whole d)
together-sub refl refl = refl

together-tm : {Γ : F.Con} {Γᴹ : Context-in Γ} {A : F.Ty Γ i} {Aᴹ : Type-in Γᴹ i A} {s t : F.Tm Γ A} {s' t' : Tm (con Γᴹ) (ty Aᴹ)} → s ≡ t → s' ≡ t' →
  _≡ω_ {A = Σω (F.Tm Γ A) (Term-in Γᴹ Aᴹ)} (s , in-whole s') (t , in-whole t')
together-tm refl refl = refl

together-int : {Γ : F.Con} {Γᴹ : Context-in Γ} {r s : F.Int Γ} {r' s' : Int (con Γᴹ)} → r ≡ s → r' ≡ s' →
  _≡ω_ {A = Σω (F.Int Γ) (Place-in Γᴹ)} (r , in-whole r') (s , in-whole s')
together-int refl refl = refl

-- The smaller language is a part of the whole one: each of its rules is a rule there.
model : Model
model = record
  { sorts = sorts
  ; substitutions = record
    { idᴹ = in-whole id ; _∘ᴹ_ = λ σᴹ δᴹ → in-whole (sub σᴹ ∘ sub δᴹ) ; _[_]Tᴹ = λ Aᴹ σᴹ → in-whole (ty Aᴹ [ sub σᴹ ]T) ; _[_]ᴹ_ = λ tᴹ σᴹ e → in-whole (tm tᴹ [ sub σᴹ ] types-same e)
    ; _[_]Iᴹ = λ rᴹ σᴹ → in-whole (int rᴹ [ sub σᴹ ]I)
    ; assᴹ = refl ; idlᴹ = refl ; idrᴹ = refl ; [id]Tᴹ = refl ; [∘]Tᴹ = refl ; [id]Iᴹ = refl ; [∘]Iᴹ = refl ; [id]tᴹ = λ e → refl ; [∘]tᴹ = λ a b c → refl }
  ; contexts = record
    { ◇ᴹ = in-whole ◇ ; εᴹ = in-whole ε ; ε∘ᴹ = refl ; ◇ηᴹ = together-sub F.◇η ◇η
    ; _▷ᴹ_ = λ Γᴹ Aᴹ → in-whole (con Γᴹ ▷ ty Aᴹ) ; pᴹ = in-whole p ; qᴹ = λ e → in-whole (q (types-same e)) ; _,ᴹ_[_] = λ σᴹ tᴹ e → in-whole (sub σᴹ , tm tᴹ [ types-same e ])
    ; ,∘ᴹ = λ e a → refl ; p∘ᴹ = λ e → refl ; q[]ᴹ = λ e a b c → refl ; pqᴹ = λ a b → refl ; pq∘ᴹ = λ a b c → refl
    ; _▷Iᴹ = λ Γᴹ → in-whole (con Γᴹ ▷I) ; pIᴹ = in-whole pI ; qIᴹ = in-whole qI ; _,Iᴹ_ = λ σᴹ rᴹ → in-whole (sub σᴹ ,I int rᴹ) ; startᴹ = in-whole start ; finishᴹ = in-whole finish
    ; ,I∘ᴹ = refl ; pI∘ᴹ = refl ; qI[]ᴹ = refl ; pqIᴹ = refl ; pqI∘ᴹ = refl ; start[]ᴹ = refl ; finish[]ᴹ = refl }
  ; places = record
    { oppositeᴹ = λ rᴹ → in-whole (opposite (int rᴹ)) ; _∪ᴹ_ = λ rᴹ sᴹ → in-whole (int rᴹ ∪ int sᴹ) ; _∩ᴹ_ = λ rᴹ sᴹ → in-whole (int rᴹ ∩ int sᴹ)
    ; opposite[]ᴹ = refl ; ∪[]ᴹ = refl ; ∩[]ᴹ = refl ; opposite-startᴹ = refl ; opposite-finishᴹ = refl ; opposite-oppositeᴹ = refl ; opposite-∪ᴹ = refl ; opposite-∩ᴹ = refl
    ; start-∪ᴹ = refl ; ∪-startᴹ = refl ; finish-∪ᴹ = refl ; ∪-finishᴹ = refl ; start-∩ᴹ = refl ; ∩-startᴹ = refl ; finish-∩ᴹ = refl ; ∩-finishᴹ = refl
    ; ∪-swapᴹ = λ {r = r} {s = s} rᴹ sᴹ → together-int (F.∪-swap r s) (∪-swap (int rᴹ) (int sᴹ))
    ; ∪-regroupᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → together-int (F.∪-regroup r s t) (∪-regroup (int rᴹ) (int sᴹ) (int tᴹ))
    ; ∪-absorbsᴹ = λ {r = r} {s = s} rᴹ sᴹ → together-int (F.∪-absorbs r s) (∪-absorbs (int rᴹ) (int sᴹ))
    ; ∩-over-∪ᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → together-int (F.∩-over-∪ r s t) (∩-over-∪ (int rᴹ) (int sᴹ) (int tᴹ)) }
  ; functions = record
    { Πᴹ = λ Aᴹ Bᴹ → in-whole (Π (ty Aᴹ) (ty Bᴹ)) ; lamᴹ = λ tᴹ e → in-whole (lam (tm tᴹ) (types-same e))
    ; appᴹ = λ {Bᴹ = Bᴹ} tᴹ e uᴹ a d → in-whole (app {B = ty Bᴹ} (tm tᴹ) (types-same e) (tm uᴹ) (types-same d))
    ; Π[]ᴹ = λ l → refl ; lam[]ᴹ = λ l e e' e'' → refl ; app[]ᴹ = λ l e a d e' f b g → refl ; Πβᴹ = λ e e' a d → refl ; Πηᴹ = λ l e a d → together-tm F.Πη Πη }
  ; pairs = record
    { Σᴹ = λ Aᴹ Bᴹ → in-whole (Σ (ty Aᴹ) (ty Bᴹ)) ; pairᴹ = λ {Bᴹ = Bᴹ} tᴹ a uᴹ e → in-whole (pair {B = ty Bᴹ} (tm tᴹ) (tm uᴹ) (types-same e))
    ; part₁ᴹ = λ {Bᴹ = Bᴹ} tᴹ e d → in-whole (part₁ {B = ty Bᴹ} (tm tᴹ) (types-same e) (types-same d)) ; part₂ᴹ = λ {Bᴹ = Bᴹ} tᴹ e a d → in-whole (part₂ {B = ty Bᴹ} (tm tᴹ) (types-same e) (types-same d))
    ; Σ[]ᴹ = λ l → refl ; pair[]ᴹ = λ l a e e' b g e'' → refl ; part₁[]ᴹ = λ l e d e' f d' → refl ; part₂[]ᴹ = λ l e a d e' f b d' → refl
    ; part₁-pairᴹ = λ a e e' d d' → refl ; part₂-pairᴹ = λ a a' e e' d d' → refl ; pair-partsᴹ = λ a → together-tm F.pair-parts pair-parts }
  ; paths = record
    { operations = record
      { Pathᴹ = λ Aᴹ xᴹ yᴹ → in-whole (Path (ty Aᴹ) (tm xᴹ) (tm yᴹ)) ; alongᴹ = λ tᴹ a b e → in-whole (along (tm tᴹ) (terms-same a) (terms-same b) (types-same e))
      ; pointᴹ = λ {Aᴹ = Aᴹ} tᴹ e rᴹ d → in-whole (point {A = ty Aᴹ} (tm tᴹ) (types-same e) (int rᴹ) (types-same d)) }
    ; laws = record
      { Path[]ᴹ = λ a b → refl ; along[]ᴹ = λ f g a b a' b' e e' e'' → refl ; point[]ᴹ = λ f g e d e' e'' d' → refl ; Pathβᴹ = λ a b e e' d → refl ; point-startᴹ = λ e d d' → refl ; point-finishᴹ = λ e d d' → refl }
    ; extensionality = record { Pathηᴹ = λ f g e d a b → together-tm F.Pathη Pathη } }
  ; universes = record
    { Uᴹ = λ i → in-whole (U i) ; Elᴹ = λ tᴹ → in-whole (El (tm tᴹ)) ; codeᴹ = λ Aᴹ e → in-whole (code (ty Aᴹ) (types-same e))
    ; U[]ᴹ = refl ; El[]ᴹ = λ e → refl ; code[]ᴹ = λ e e' e'' → refl ; Elcodeᴹ = λ e → refl ; codeElᴹ = λ e e' → refl
    ; Upᴹ = λ Aᴹ → in-whole (Up (ty Aᴹ)) ; raiseᴹ = λ tᴹ e → in-whole (raise (tm tᴹ) (types-same e)) ; lowerᴹ = λ {Aᴹ = Aᴹ} tᴹ e d → in-whole (lower {A = ty Aᴹ} (tm tᴹ) (types-same e) (types-same d))
    ; Up[]ᴹ = refl ; raise[]ᴹ = λ e e' e'' → refl ; lower[]ᴹ = λ e d e' e'' d' → refl ; Upβᴹ = λ e e' d d' → refl ; Upηᴹ = λ e d e' e'' → refl }
  }

open Hold model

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
whole-functions : {A : F.Ty Γ' i} {B : F.Ty (Γ' F.▷ A) i} → whole-type (F.Π A B) ≡ Π (whole-type A) (whole-type B)
whole-functions = refl

whole-pairs : {A : F.Ty Γ' i} {B : F.Ty (Γ' F.▷ A) i} → whole-type (F.Σ A B) ≡ Σ (whole-type A) (whole-type B)
whole-pairs = refl

whole-universe : whole-type (F.U {Γ'} i) ≡ U i
whole-universe = refl
