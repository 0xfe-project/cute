module Closed.Functions where

open import Equality
open import Syntax
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Closed.Base
open import Closed.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Functions sorts substitutions contexts

-- A function is computable if it sends computable arguments to computable values.
Πᶜ : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴹ : Tyᴹ Γᴹ i A) → Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B → Tyᴹ Γᴹ i (Π A B)
Πᶜ {A = A} {B} Aᴹ Bᴹ = ty λ γ γᴹ f → ∀ a (aᴹ : of Aᴹ γ γᴹ a) →
  of Bᴹ (_,_[_] {A = A} γ a refl) (γᴹ , aᴹ) (app {A = A [ γ ]T} {B = B [ γ ↑ ]T} f refl a refl)

values : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B) (t : Tm Γ (Π A B)) → Setω
values {Γᴹ = Γᴹ} {A} {B} Aᴹ Bᴹ t = ∀ γ (γᴹ : on Γᴹ γ) a (aᴹ : of Aᴹ γ γᴹ a) →
  of Bᴹ (_,_[_] {A = A} γ a refl) (γᴹ , aᴹ) (app {A = A [ γ ]T} {B = B [ γ ↑ ]T} (t [ γ ] refl) refl a refl)

-- Equal functions are computable in the same way if their values are.
same-values : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B}
  {s t : Tm Γ (Π A B)} (sᴹ : Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ) s) (tᴹ : Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ) t) (e : s ≡ t) →
  _≡ω_ {A = values Aᴹ Bᴹ t} (λ γ γᴹ a aᴹ → carry (λ v _ → of Bᴹ (_,_[_] {A = A} γ a refl) (γᴹ , aᴹ) (term v)) (value sᴹ γ γᴹ a aᴹ)
      (closed-equal (cong (λ t → app {A = A [ γ ]T} {B = B [ γ ↑ ]T} (t [ γ ] refl) refl a refl) e))) (value tᴹ) →
  _≡ω_ {A = Σω (Tm Γ (Π A B)) (Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ))} (s , sᴹ) (t , tᴹ)
same-values sᴹ tᴹ refl refl = refl

applied : {Γᴹ : Conᴹ Γ} {A C D : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ C} {u : Tm Γ A} {Aᴹ : Tyᴹ Γᴹ i A}
  {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B} {Cᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} → Tmᴹ Γᴹ Cᴹ t → (e : Cᴹ is Πᶜ Aᴹ Bᴹ) (uᴹ : Tmᴹ Γᴹ Aᴹ u)
  (d : Dᴹ is Bᴹ [ one uᴹ refl ]ᶜ) → Tmᴹ Γᴹ Dᴹ (app t (fstω e) u (fstω d))
applied {A = A} {B = B} {t = t} {u} {Aᴹ} {Bᴹ} tᴹ e uᴹ d = tm λ γ γᴹ →
  cast d γ γᴹ (app (t [ γ ] refl) (cong (_[ γ ]T) (fstω e)) (u [ γ ] refl) refl)
    (carry (λ X e → (s : Tm ◇ (fst X [ γ ]T)) → of (snd X) γ γᴹ s → ∀ a (aᴹ : of Aᴹ γ γᴹ a) →
        of Bᴹ (_,_[_] {A = A} γ a refl) (γᴹ , aᴹ) (app {A = A [ γ ]T} {B = B [ γ ↑ ]T} s (cong (_[ γ ]T) (sym (fstω e))) a refl))
      (λ s sᴹ → sᴹ) (symω e) (t [ γ ] refl) (value tᴹ γ γᴹ) (u [ γ ] refl) (value uᴹ γ γᴹ))

functions : Functions
functions = record
  { Πᴹ = Πᶜ
  ; lamᴹ = λ {t = t} tᴹ e → tm λ γ γᴹ → cast e γ γᴹ (lam (t [ γ ↑ ] refl) refl) λ a aᴹ → value tᴹ (γ , a [ refl ]) (γᴹ , aᴹ)
  ; appᴹ = λ {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} tᴹ e uᴹ a d → applied {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} tᴹ e uᴹ d
  ; Π[]ᴹ = λ l → refl
  ; lam[]ᴹ = λ { l refl refl e'' → refl }
  ; app[]ᴹ = λ { l refl a refl refl f b g → refl }
  ; Πβᴹ = λ { refl e' a refl → refl }
  ; Πηᴹ = λ {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} {tᴹ = tᴹ} l e a d → same-values {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} _ tᴹ Πη refl
  }
