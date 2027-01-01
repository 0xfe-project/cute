module WithoutTypes where

open import Equality
open import Syntax
open import Syntax.Always
open import Syntax.Glued
open import Model
open import Model.Sorts
open import Induction
open import Cubes.Cube
open import Cubes.Decisions using (Decisions; ⊥ᵖ)
open import Decided using (One; one; decisions)
import Model.Substitutions
import Model.Contexts
import Model.Places
import Model.Faces
import Model.Always

-- A context without its types. Only its places and its faces are left, so this is again a context of the language.
record Left-con (Γ : Con) : Setω₁ where
  constructor con
  field left : Con
open Left-con

record Left-sub (Δᴹ : Left-con Δ) (Γᴹ : Left-con Γ) (σ : Sub Δ Γ) : Setω where
  constructor sub
  field left-sub : Sub (left Δᴹ) (left Γᴹ)
open Left-sub

record Left-int (Γᴹ : Left-con Γ) (r : Int Γ) : Setω where
  constructor int
  field left-int : Int (left Γᴹ)
open Left-int

sorts : Sorts
sorts = record { Conᴹ = Left-con ; Subᴹ = Left-sub ; Tyᴹ = λ _ _ _ → One ; Tmᴹ = λ _ _ _ → One ; Intᴹ = Left-int }

open Sorts sorts
open Model.Substitutions sorts

substitutions : Substitutions
substitutions = record
  { idᴹ = sub id ; _∘ᴹ_ = λ σᴹ δᴹ → sub (left-sub σᴹ ∘ left-sub δᴹ) ; _[_]Tᴹ = λ _ _ → one ; _[_]ᴹ_ = λ _ _ _ → one
  ; _[_]Iᴹ = λ rᴹ σᴹ → int (left-int rᴹ [ left-sub σᴹ ]I)
  ; assᴹ = refl ; idlᴹ = refl ; idrᴹ = refl ; [id]Tᴹ = refl ; [∘]Tᴹ = refl ; [id]Iᴹ = refl ; [∘]Iᴹ = refl ; [id]tᴹ = λ _ → refl ; [∘]tᴹ = λ _ _ _ → refl
  }
open Substitutions substitutions
open Model.Contexts sorts substitutions

onto-empty : {Γᴹ : Left-con Γ} {σ : Sub Γ ◇} {τ : Sub (left Γᴹ) ◇} → σ ≡ ε → τ ≡ ε → _≡ω_ {A = Σω (Sub Γ ◇) (Left-sub Γᴹ (con ◇))} (σ , sub τ) (ε , sub ε)
onto-empty refl refl = refl

contexts : Contexts
contexts = record
  { ◇ᴹ = con ◇ ; εᴹ = sub ε ; ε∘ᴹ = refl ; ◇ηᴹ = onto-empty ◇η ◇η
  ; _▷ᴹ_ = λ Γᴹ _ → con (left Γᴹ) ; pᴹ = sub id ; qᴹ = λ _ → one ; _,ᴹ_[_] = λ σᴹ _ _ → sub (left-sub σᴹ)
  ; ,∘ᴹ = λ _ _ → refl ; p∘ᴹ = λ _ → refl ; q[]ᴹ = λ _ _ _ _ → refl ; pqᴹ = λ _ _ → refl ; pq∘ᴹ = λ _ _ _ → refl
  ; _▷Iᴹ = λ Γᴹ → con (left Γᴹ ▷I) ; pIᴹ = sub pI ; qIᴹ = int qI ; _,Iᴹ_ = λ σᴹ rᴹ → sub (left-sub σᴹ ,I left-int rᴹ)
  ; startᴹ = int start ; finishᴹ = int finish
  ; ,I∘ᴹ = refl ; pI∘ᴹ = refl ; qI[]ᴹ = refl ; pqIᴹ = refl ; pqI∘ᴹ = refl ; start[]ᴹ = refl ; finish[]ᴹ = refl
  }
open Contexts contexts
open Model.Places sorts substitutions contexts

same-place : {Γᴹ : Left-con Γ} {r s : Int Γ} {k l : Int (left Γᴹ)} → r ≡ s → k ≡ l → _is-place_ {Γᴹ = Γᴹ} {r} {s} (int k) (int l)
same-place refl refl = refl

left-same : {Γᴹ : Left-con Γ} {r s : Int Γ} {rᴹ : Left-int Γᴹ r} {sᴹ : Left-int Γᴹ s} → rᴹ is-place sᴹ → left-int rᴹ ≡ left-int sᴹ
left-same refl = refl

places : Places
places = record
  { oppositeᴹ = λ rᴹ → int (opposite (left-int rᴹ)) ; _∪ᴹ_ = λ rᴹ sᴹ → int (left-int rᴹ ∪ left-int sᴹ) ; _∩ᴹ_ = λ rᴹ sᴹ → int (left-int rᴹ ∩ left-int sᴹ)
  ; opposite[]ᴹ = refl ; ∪[]ᴹ = refl ; ∩[]ᴹ = refl ; opposite-startᴹ = refl ; opposite-finishᴹ = refl
  ; opposite-oppositeᴹ = refl ; opposite-∪ᴹ = refl ; opposite-∩ᴹ = refl
  ; start-∪ᴹ = refl ; ∪-startᴹ = refl ; finish-∪ᴹ = refl ; ∪-finishᴹ = refl ; start-∩ᴹ = refl ; ∩-startᴹ = refl ; finish-∩ᴹ = refl ; ∩-finishᴹ = refl
  ; ∪-swapᴹ = λ {r = r} {s = s} rᴹ sᴹ → same-place (∪-swap r s) (∪-swap (left-int rᴹ) (left-int sᴹ))
  ; ∪-regroupᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → same-place (∪-regroup r s t) (∪-regroup (left-int rᴹ) (left-int sᴹ) (left-int tᴹ))
  ; ∪-absorbsᴹ = λ {r = r} {s = s} rᴹ sᴹ → same-place (∪-absorbs r s) (∪-absorbs (left-int rᴹ) (left-int sᴹ))
  ; ∩-over-∪ᴹ = λ {r = r} {s} {t} rᴹ sᴹ tᴹ → same-place (∩-over-∪ r s t) (∩-over-∪ (left-int rᴹ) (left-int sᴹ) (left-int tᴹ))
  }
open Places places
open Model.Faces sorts substitutions contexts places

one-term : {A : Ty Γ i} {t u : Tm Γ A} → t ≡ u → _≡ω_ {A = Σω (Tm Γ A) (λ _ → One)} (t , one) (u , one)
one-term refl = refl

one-type : {A B : Ty Γ i} → A ≡ B → _≡ω_ {A = Σω (Ty Γ i) (λ _ → One)} (A , one) (B , one)
one-type refl = refl

faces : Faces
faces = record
  { _▷Fᴹ_ = λ Γᴹ rᴹ → con (left Γᴹ ▷F left-int rᴹ) ; pFᴹ = sub pF ; on-faceᴹ = same-place on-face on-face
  ; _,Fᴹ_ = λ σᴹ e → sub (left-sub σᴹ ,F left-same e) ; ,F∘ᴹ = λ _ _ → refl ; pF∘ᴹ = λ _ → refl ; pqFᴹ = λ _ → refl ; pqF∘ᴹ = λ _ → refl
  ; splitᴹ = λ _ _ _ _ _ _ _ _ → one
  ; split[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl
  ; split-firstᴹ = λ {A = A} {r = r} {s} {t} {u} h _ _ _ _ _ a e f _ → one-term (split-first {A = A} {r = r} {s} {fstω h} {t} {u} {fstω a} {fstω e} (fstω f))
  ; split-secondᴹ = λ {A = A} {r = r} {s} {t} {u} h _ _ _ _ _ a e f _ → one-term (split-second {A = A} {r = r} {s} {fstω h} {t} {u} {fstω a} {fstω e} (fstω f))
  ; split-sameᴹ = λ {r = r} {s} {t} h _ _ _ _ _ → one-term (split-same {r = r} {s} (fstω h) t)
  ; absurdᴹ = λ _ _ → one
  ; absurd-anyᴹ = λ {t = t} e _ → one-term (absurd-any (fstω e) t)
  }
open Faces faces

always-places : Model.Always.Always sorts substitutions contexts places faces
always-places = record
  { alwaysᴹ = λ rᴹ → int (always (left-int rᴹ)) ; always[]ᴹ = refl ; always-startᴹ = refl ; always-finishᴹ = refl
  ; always-sameᴹ = λ _ → refl ; always-opposite-sameᴹ = λ _ → refl ; always-∪ᴹ = refl ; always-∩ᴹ = refl ; always-lineᴹ = refl ; always-opposite-lineᴹ = refl
  ; everywhereᴹ = λ {r = r} rᴹ → same-place (everywhere r) (everywhere (left-int rᴹ))
  }

places-left : Model
places-left = record
  { sorts = sorts ; substitutions = substitutions ; contexts = contexts ; places = places ; faces = faces ; throughout = always-places
  ; functions = record
    { Πᴹ = λ _ _ → one ; lamᴹ = λ _ _ → one ; appᴹ = λ _ _ _ _ _ → one ; Π[]ᴹ = λ _ → refl ; lam[]ᴹ = λ _ _ _ _ → refl
    ; app[]ᴹ = λ _ _ _ _ _ _ _ _ → refl ; Πβᴹ = λ _ _ _ _ → refl ; Πηᴹ = λ _ _ _ _ → one-term Πη }
  ; pairs = record
    { Σᴹ = λ _ _ → one ; pairᴹ = λ _ _ _ _ → one ; part₁ᴹ = λ _ _ _ → one ; part₂ᴹ = λ _ _ _ _ → one ; Σ[]ᴹ = λ _ → refl ; pair[]ᴹ = λ _ _ _ _ _ _ _ → refl
    ; part₁[]ᴹ = λ _ _ _ _ _ _ → refl ; part₂[]ᴹ = λ _ _ _ _ _ _ _ _ → refl ; part₁-pairᴹ = λ _ _ _ _ _ → refl ; part₂-pairᴹ = λ _ _ _ _ _ _ → refl
    ; pair-partsᴹ = λ {t = t} _ → one-term (pair-parts {t = t}) }
  ; sums = record
    { Sumᴹ = λ _ _ → one ; inlᴹ = λ _ _ → one ; inrᴹ = λ _ _ → one ; Sum[]ᴹ = refl ; inl[]ᴹ = λ _ _ _ → refl ; inr[]ᴹ = λ _ _ _ → refl
    ; casesᴹ = λ _ _ _ _ _ _ _ _ → one ; cases[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl ; cases-inlᴹ = λ _ _ _ _ _ _ _ → refl ; cases-inrᴹ = λ _ _ _ _ _ _ _ → refl }
  ; small = record
    { Emptyᴹ = one ; Empty[]ᴹ = refl ; no-caseᴹ = λ _ _ _ _ → one ; no-case[]ᴹ = λ _ _ _ _ _ _ _ _ → refl
    ; Unitᴹ = one ; Unit[]ᴹ = refl ; unitᴹ = λ _ → one ; unit[]ᴹ = λ _ _ _ → refl ; one-caseᴹ = λ _ _ _ _ _ → one ; one-case[]ᴹ = λ _ _ _ _ _ _ _ _ _ → refl ; one-case-unitᴹ = λ _ _ _ _ → refl }
  ; paths = record
    { operations = record { Pathᴹ = λ _ _ _ → one ; alongᴹ = λ _ _ _ _ → one ; pointᴹ = λ _ _ _ _ → one }
    ; laws = record
      { Path[]ᴹ = λ _ _ → refl ; along[]ᴹ = λ _ _ _ _ _ _ _ _ _ → refl ; point[]ᴹ = λ _ _ _ _ _ _ _ → refl
      ; Pathβᴹ = λ _ _ _ _ _ → refl ; point-startᴹ = λ _ _ _ → refl ; point-finishᴹ = λ _ _ _ → refl }
    ; extensionality = record { Pathηᴹ = λ _ _ _ _ _ _ → one-term Pathη } }
  ; numbers = record
    { ℕᴹ = one ; zeᴹ = λ _ → one ; suᴹ = λ _ _ → one ; ℕ[]ᴹ = refl ; ze[]ᴹ = λ _ _ _ → refl ; su[]ᴹ = λ _ _ _ _ → refl
    ; recᴹ = λ _ _ _ _ _ _ _ _ _ → one ; reczeᴹ = λ _ _ _ _ _ _ _ → refl ; recsuᴹ = λ _ _ _ _ _ _ _ → refl
    ; rec[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl }
  ; transport = record
    { transpᴹ = λ _ _ _ _ _ → one ; transp[]ᴹ = λ _ _ _ _ _ _ → refl
    ; transp-reachedᴹ = λ {A = A} {r} {t} c d f e → one-term (transp-reached {A = A} {r} {fstω c} {t} {d = fstω d} (fstω f)) }
  ; compositions = record
    { compᴹ = λ _ _ _ _ _ _ _ → one ; comp[]ᴹ = λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → refl ; comp-zeᴹ = λ _ _ _ _ _ _ _ → refl
    ; comp-suᴹ = λ _ _ _ _ _ _ _ _ _ _ _ → refl
    ; comp-reachedᴹ = λ {A = A} {r = r} {s} {u} {a} c _ _ _ _ b e f _ _ → one-term (comp-reached {A = A} {r = r} {s} {fstω c} {u} {a} {fstω b} {e = fstω e} (fstω f)) }
  ; universes = record
    { Uᴹ = λ _ → one ; Elᴹ = λ _ → one ; codeᴹ = λ _ _ → one ; U[]ᴹ = refl ; El[]ᴹ = λ _ → refl ; code[]ᴹ = λ _ _ _ → refl
    ; Elcodeᴹ = λ _ → refl ; codeElᴹ = λ _ _ → refl ; Upᴹ = λ _ → one ; raiseᴹ = λ _ _ → one ; lowerᴹ = λ _ _ _ → one
    ; Up[]ᴹ = refl ; raise[]ᴹ = λ _ _ _ → refl ; lower[]ᴹ = λ _ _ _ _ _ → refl ; Upβᴹ = λ _ _ _ _ → refl ; Upηᴹ = λ _ _ _ _ → refl }
  ; glued = record
    { Gluedᴹ = λ _ → one ; Glued[]ᴹ = λ _ → refl ; Glued-reachedᴹ = λ {g = g} gᴹ f → one-type (Glued-reached g (fstω f))
    ; unglueᴹ = λ _ _ _ _ → one ; unglue[]ᴹ = λ _ _ _ _ _ _ → refl ; glueᴹ = λ _ _ _ _ _ → one ; glue[]ᴹ = λ _ _ _ _ _ _ _ _ _ → refl
    ; unglue-glueᴹ = λ _ _ _ _ _ _ _ _ → refl ; glue-reachedᴹ = λ {g = g} gᴹ {t} {b} _ _ h f → one-term (glue-reached g t b (fstω h) (fstω f))
    ; unglue-reachedᴹ = λ {g = g} gᴹ {t} _ _ → one-term (unglue-reached g t) ; glue-unglueᴹ = λ {g = g} gᴹ {t} _ _ → one-term (glue-unglue g t)
    ; transp-Uᴹ = λ {r = r} {t} _ c _ _ d _ → one-term (transp-U r (fstω c) t (fstω d)) ; comp-Uᴹ = λ {A = A} {B} _ _ c _ _ _ _ b e _ b' _ _ → one-term (comp-U (fstω c) A B (fstω b) (fstω e)) }
  }

open Hold places-left using (every-con; equal-int)
open Decisions decisions using (ends-apart)

-- Contexts with variables and places, and without faces
data No-face : Con → Set where
  nothing : No-face ◇
  _and-variable : {A : Ty Γ i} → No-face Γ → No-face (Γ ▷ A)
  _and-place : No-face Γ → No-face (Γ ▷I)

-- In such a context, the start is not the finish.
ends-differ : No-face Γ → start {Γ} ≡ finish → ⊥ᵖ
ends-differ {Γ = Γ} n e = by (cube-left n)
  where
  data Is-cube : Con → Set where
    is-cube : ∀ Ψ → Is-cube (cube Ψ)
  more : ∀ {Γ} → Is-cube Γ → Is-cube (Γ ▷I)
  more (is-cube Ψ) = is-cube (Ψ +)
  cube-left : ∀ {Γ} → No-face Γ → Is-cube (left (every-con Γ))
  cube-left nothing = is-cube ∙
  cube-left (n and-variable) = cube-left n
  cube-left (n and-place) = more (cube-left n)
  apart : ∀ {Γ} → Is-cube Γ → start {Γ} ≡ finish → ⊥ᵖ
  apart (is-cube Ψ) = ends-apart Ψ
  by : Is-cube (left (every-con Γ)) → ⊥ᵖ
  by c = apart c (left-same (equal-int e))
