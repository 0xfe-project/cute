import Cubes.Decisions

module Moving.Faces (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Always
open import Cubes.Base Variables using (int)
open import Cubes.KanTypes Variables using (raw)
import Cubes.Splits
import Cubes.Contexts
open import Moving.Base Variables
import Model.Places
import Model.Faces
import Model.Always

private
  module O = Model.Faces.Faces (Cubes.Splits.faces Variables decisions)
open Model.Places sorts substitutions contexts

private
  same : {Γᴹ : Conᴹ Γ} {r s : Int Γ} → r ≡ s → _is-place_ {Γᴹ = Γᴹ} {r} {s} int int
  same refl = refl

-- Nothing is said about places, so equal places are equal here too.
places : Places
places = record
  { oppositeᴹ = λ _ → int ; _∪ᴹ_ = λ _ _ → int ; _∩ᴹ_ = λ _ _ → int
  ; opposite[]ᴹ = refl ; ∪[]ᴹ = refl ; ∩[]ᴹ = refl ; opposite-startᴹ = refl ; opposite-finishᴹ = refl
  ; opposite-oppositeᴹ = refl ; opposite-∪ᴹ = refl ; opposite-∩ᴹ = refl
  ; start-∪ᴹ = refl ; ∪-startᴹ = refl ; finish-∪ᴹ = refl ; ∪-finishᴹ = refl
  ; start-∩ᴹ = refl ; ∩-startᴹ = refl ; finish-∩ᴹ = refl ; ∩-finishᴹ = refl
  ; ∪-swapᴹ = λ {r = r} {s = s} _ _ → same (∪-swap r s)
  ; ∪-regroupᴹ = λ {r = r} {s} {t} _ _ _ → same (∪-regroup r s t)
  ; ∪-absorbsᴹ = λ {r = r} {s = s} _ _ → same (∪-absorbs r s)
  ; ∩-over-∪ᴹ = λ {r = r} {s} {t} _ _ _ → same (∩-over-∪ r s t)
  }
open Model.Faces sorts substitutions contexts places

faces : Faces
faces = record
  { _▷Fᴹ_ = O._▷Fᴹ_
  ; pFᴹ = λ {rᴹ = rᴹ} → O.pFᴹ {rᴹ = rᴹ}
  ; on-faceᴹ = λ {rᴹ = rᴹ} → O.on-faceᴹ {rᴹ = rᴹ}
  ; _,Fᴹ_ = λ {rᴹ = rᴹ} → O._,Fᴹ_ {rᴹ = rᴹ}
  ; ,F∘ᴹ = λ {rᴹ = rᴹ} {σᴹ} {δᴹ} → O.,F∘ᴹ {rᴹ = rᴹ} {σᴹ} {δᴹ}
  ; pF∘ᴹ = λ {rᴹ = rᴹ} {σᴹ} → O.pF∘ᴹ {rᴹ = rᴹ} {σᴹ}
  ; pqFᴹ = λ {rᴹ = rᴹ} → O.pqFᴹ {rᴹ = rᴹ}
  ; pqF∘ᴹ = λ {rᴹ = rᴹ} {σᴹ} → O.pqF∘ᴹ {rᴹ = rᴹ} {σᴹ}
  ; splitᴹ = λ {Aᴹ = Aᴷ} {Cᴷ} {rᴹ} {sᴹ} h tᴹ uᴹ m c d a e → O.splitᴹ {Aᴹ = raw Aᴷ} {raw Cᴷ} {rᴹ} {sᴹ} h tᴹ uᴹ m (raw-is c) (raw-is d) a (raw-is e)
  ; split[]ᴹ = λ {Aᴹ = Aᴷ} {Cᴷ} {rᴹ} {sᴹ} h tᴹ uᴹ m c d a e {σᴹ = σᴹ} {Xᴹ = Xᴷ} e' h' k l v w m' c' d' a' e'' →
      O.split[]ᴹ {Aᴹ = raw Aᴷ} {raw Cᴷ} {rᴹ} {sᴹ} h tᴹ uᴹ m (raw-is c) (raw-is d) a (raw-is e) {σᴹ = σᴹ} {Xᴹ = raw Xᴷ} (raw-is e') h' k l (raw-is v) (raw-is w) m' (raw-is c') (raw-is d') a' (raw-is e'')
  ; split-firstᴹ = λ {Aᴹ = Aᴷ} {Cᴷ} {rᴹ} {sᴹ} h tᴹ uᴹ m c d a e f e' → O.split-firstᴹ {Aᴹ = raw Aᴷ} {raw Cᴷ} {rᴹ} {sᴹ} h tᴹ uᴹ m (raw-is c) (raw-is d) a (raw-is e) f (raw-is e')
  ; split-secondᴹ = λ {Aᴹ = Aᴷ} {Cᴷ} {rᴹ} {sᴹ} h tᴹ uᴹ m c d a e f e' → O.split-secondᴹ {Aᴹ = raw Aᴷ} {raw Cᴷ} {rᴹ} {sᴹ} h tᴹ uᴹ m (raw-is c) (raw-is d) a (raw-is e) f (raw-is e')
  ; split-sameᴹ = λ {Aᴹ = Aᴷ} {rᴹ} {sᴹ} h tᴹ m c d a → O.split-sameᴹ {Aᴹ = raw Aᴷ} {rᴹ} {sᴹ} h tᴹ m (raw-is c) (raw-is d) a
  ; absurdᴹ = λ e Aᴷ → O.absurdᴹ e (raw Aᴷ)
  ; absurd-anyᴹ = λ {Aᴹ = Aᴷ} e tᴹ → O.absurd-anyᴹ {Aᴹ = raw Aᴷ} e tᴹ
  }

open Model.Always sorts substitutions contexts places faces

throughout : Always
throughout = record
  { alwaysᴹ = λ _ → int
  ; always[]ᴹ = refl
  ; always-startᴹ = refl
  ; always-finishᴹ = refl
  ; always-sameᴹ = λ _ → refl
  ; always-opposite-sameᴹ = λ _ → refl
  ; always-∪ᴹ = refl
  ; always-∩ᴹ = refl
  ; always-lineᴹ = refl
  ; always-opposite-lineᴹ = refl
  ; everywhereᴹ = λ {r = r} _ → same (everywhere r)
  }
