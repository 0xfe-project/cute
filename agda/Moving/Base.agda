module Moving.Base (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Model.Sorts
open import Cubes.Base Variables using (Conᶜ; Subᶜ; Tyᶜ; Tmᶜ; Intᶜ; retype)
open import Cubes.KanTypes Variables using (Tyᴷ; raw; _[_]ᴷ)
import Cubes.Base
import Cubes.Contexts
import Model.Substitutions
import Model.Contexts

-- Types together with how their elements are carried along lines and how sides are composed in them. Terms only depend on the elements.
sorts : Sorts
sorts = record { Conᴹ = Conᶜ ; Subᴹ = Subᶜ ; Tyᴹ = Tyᴷ ; Tmᴹ = λ Γᴹ Aᴷ t → Tmᶜ Γᴹ (raw Aᴷ) t ; Intᴹ = Intᶜ }

open Sorts sorts public
open Model.Substitutions sorts public

private
  module B = Cubes.Base Variables
  module K = Model.Substitutions.Substitutions B.substitutions
  module C = Model.Contexts.Contexts (Cubes.Contexts.contexts Variables)

raw-is : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴷ : Tyᴷ Γᴹ i A} {Bᴷ : Tyᴷ Γᴹ i B} → Bᴷ is Aᴷ → raw Bᴷ B.is raw Aᴷ
raw-is refl = refl

substitutions : Substitutions
substitutions = record
  { idᴹ = K.idᴹ
  ; _∘ᴹ_ = K._∘ᴹ_
  ; _[_]Tᴹ = λ Aᴷ σᴹ → Aᴷ [ σᴹ ]ᴷ
  ; _[_]ᴹ_ = λ tᴹ σᴹ e → tᴹ K.[ σᴹ ]ᴹ raw-is e
  ; _[_]Iᴹ = K._[_]Iᴹ
  ; assᴹ = refl
  ; idlᴹ = refl
  ; idrᴹ = refl
  ; [id]Tᴹ = refl
  ; [∘]Tᴹ = refl
  ; [id]Iᴹ = refl
  ; [∘]Iᴹ = refl
  ; [id]tᴹ = λ e → refl
  ; [∘]tᴹ = λ { refl refl e'' → refl }
  }
open Substitutions substitutions public
open Model.Contexts sorts substitutions public

contexts : Contexts
contexts = record
  { ◇ᴹ = C.◇ᴹ
  ; εᴹ = C.εᴹ
  ; ε∘ᴹ = refl
  ; ◇ηᴹ = C.◇ηᴹ
  ; _▷ᴹ_ = λ Γᴹ Aᴷ → Γᴹ C.▷ᴹ raw Aᴷ
  ; pᴹ = λ {Aᴹ = Aᴷ} → C.pᴹ {Aᴹ = raw Aᴷ}
  ; qᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} e → C.qᴹ {Aᴹ = raw Aᴷ} {raw Xᴷ} (raw-is e)
  ; _,ᴹ_[_] = λ {Aᴹ = Aᴷ} σᴹ tᴹ e → C._,ᴹ_[_] {Aᴹ = raw Aᴷ} σᴹ tᴹ (raw-is e)
  ; ,∘ᴹ = λ {Aᴹ = Aᴷ} {σᴹ} {Xᴷ} {tᴹ} {δᴹ} e a → C.,∘ᴹ {Aᴹ = raw Aᴷ} {σᴹ} {raw Xᴷ} {tᴹ} {δᴹ} (raw-is e) (raw-is a)
  ; p∘ᴹ = λ {Xᴹ = Xᴷ} {σᴹ = σᴹ} {tᴹ = tᴹ} {Aᴹ = Aᴷ} e → C.p∘ᴹ {Xᴹ = raw Xᴷ} {σᴹ = σᴹ} {tᴹ = tᴹ} {Aᴹ = raw Aᴷ} (raw-is e)
  ; q[]ᴹ = λ {Aᴹ = Aᴷ} {σᴹ} {Zᴷ} {tᴹ} {Xᴷ} {Yᴷ} e a b c → C.q[]ᴹ {Aᴹ = raw Aᴷ} {σᴹ} {raw Zᴷ} {tᴹ} {raw Xᴷ} {raw Yᴷ} (raw-is e) (raw-is a) (raw-is b) (raw-is c)
  ; pqᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} a b → C.pqᴹ {Aᴹ = raw Aᴷ} {raw Xᴷ} (raw-is a) (raw-is b)
  ; pq∘ᴹ = λ {Aᴹ = Aᴷ} {Xᴷ} {σᴹ} {Yᴷ} a b c → C.pq∘ᴹ {Aᴹ = raw Aᴷ} {raw Xᴷ} {σᴹ} {raw Yᴷ} (raw-is a) (raw-is b) (raw-is c)
  ; _▷Iᴹ = C._▷Iᴹ
  ; pIᴹ = C.pIᴹ
  ; qIᴹ = C.qIᴹ
  ; _,Iᴹ_ = C._,Iᴹ_
  ; startᴹ = C.startᴹ
  ; finishᴹ = C.finishᴹ
  ; ,I∘ᴹ = refl
  ; pI∘ᴹ = refl
  ; qI[]ᴹ = refl
  ; pqIᴹ = C.pqIᴹ
  ; pqI∘ᴹ = C.pqI∘ᴹ
  ; start[]ᴹ = refl
  ; finish[]ᴹ = refl
  }
open Contexts contexts public
open import Model.Lifting sorts substitutions contexts public
