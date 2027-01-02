module Cubes.Functions (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Functions
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Functions sorts substitutions contexts

-- The values of a function at computable arguments, also after places are replaced.
-- What a value is does not matter here, only how values are shifted.
record Fun {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) (V : ∀ Φ (ρ : Φ ⇒ Ψ) a → Good (L ∥ ρ) a → Set (lev i))
  (S : ∀ Φ (ρ : Φ ⇒ Ψ) a (g : Good (L ∥ ρ) a) → V Φ ρ a g → ∀ Φ' (ρ' : Φ' ⇒ Φ) → V Φ' (ρ ∘ ρ') (a [ ρ' ] refl) (g ∣ᵍ ρ')) : Set (lev i) where
  constructor fun
  field
    call : ∀ Φ (ρ : Φ ⇒ Ψ) a (g : Good (L ∥ ρ) a) → V Φ ρ a g
    call-shift : ∀ Φ (ρ : Φ ⇒ Ψ) a (g : Good (L ∥ ρ) a) Φ' (ρ' : Φ' ⇒ Φ) → S Φ ρ a g (call Φ ρ a g) Φ' ρ' ≡ call Φ' (ρ ∘ ρ') (a [ ρ' ] refl) (g ∣ᵍ ρ')
open Fun public

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {V : ∀ Φ (ρ : Φ ⇒ Ψ) a → Good (L ∥ ρ) a → Set (lev i)}
  {S : ∀ Φ (ρ : Φ ⇒ Ψ) a (g : Good (L ∥ ρ) a) → V Φ ρ a g → ∀ Φ' (ρ' : Φ' ⇒ Φ) → V Φ' (ρ ∘ ρ') (a [ ρ' ] refl) (g ∣ᵍ ρ')} where

  fun-equal : (F G : Fun L V S) → (∀ Φ ρ a g → call F Φ ρ a g ≡ call G Φ ρ a g) → F ≡ G
  fun-equal F G e = build (pointwise λ Φ → pointwise λ ρ → pointwise λ a → pointwise λ g → e Φ ρ a g) (call-shift F) (call-shift G)
    where
    build : {c d : ∀ Φ ρ a (g : Good (L ∥ ρ) a) → V Φ ρ a g} → c ≡ d → ∀ a b → _≡_ {A = Fun L V S} (fun c a) (fun d b)
    build refl a b = refl

  fun-shift : Fun L V S → ∀ Φ (ρ : Φ ⇒ Ψ) → Fun (L ∥ ρ) (λ Φ' ρ' a g → V Φ' (ρ ∘ ρ') a (good (val g) (val-shift g))) (λ Φ' ρ' a g → S Φ' (ρ ∘ ρ') a (good (val g) (val-shift g)))
  call (fun-shift F Φ ρ) Φ' ρ' a g = call F Φ' (ρ ∘ ρ') a (good (val g) (val-shift g))
  call-shift (fun-shift F Φ ρ) Φ' ρ' a g = call-shift F Φ' (ρ ∘ ρ') a (good (val g) (val-shift g))

module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B) where

  Funᶜ : ∀ Ψ γ → Elem Γᴹ Ψ γ → Tm (cube Ψ) (Π A B [ γ ]T) → Set (lev i)
  Funᶜ Ψ γ x f = Fun (here Aᴹ x)
    (λ Φ ρ a g → of Bᴹ Φ (_,_[_] {A = A} (γ ∘ ρ) a refl) (whole {Aᴹ = Aᴹ} ((x ∣ ρ) , g)) (app {A = A [ γ ∘ ρ ]T} {B = B [ (γ ∘ ρ) ↑ ]T} (f [ ρ ] refl) refl a refl))
    (λ Φ ρ a g → of-shift Bᴹ Φ (_,_[_] {A = A} (γ ∘ ρ) a refl) (whole {Aᴹ = Aᴹ} ((x ∣ ρ) , g)) (app {A = A [ γ ∘ ρ ]T} {B = B [ (γ ∘ ρ) ↑ ]T} (f [ ρ ] refl) refl a refl))

  Πᶜ : Tyᴹ Γᴹ i (Π A B)
  of Πᶜ = Funᶜ
  of-shift Πᶜ Ψ γ x f F = fun-shift F
  of-id Πᶜ _ _ _ _ _ = refl
  of-∘ Πᶜ _ _ _ _ _ _ _ _ _ = refl

module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B} where

  lamᶜ : {t : Tm (Γ ▷ A) B} → Tmᴹ (Γᴹ ▷ᴹ Aᴹ) Bᴹ t → Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ) (lam t refl)
  lamᶜ tᴹ = tm (λ Ψ γ x → fun
      (λ Φ ρ a g → value tᴹ Φ (_,_[_] {A = A} (γ ∘ ρ) a refl) (whole {Aᴹ = Aᴹ} ((x ∣ ρ) , g)))
      (λ Φ ρ a g → value-shift tᴹ Φ (_,_[_] {A = A} (γ ∘ ρ) a refl) (whole {Aᴹ = Aᴹ} ((x ∣ ρ) , g))))
    (λ _ _ _ _ _ → refl)

  use : {C : Ty Γ i} {Cᴹ : Tyᴹ Γᴹ i C} (e : Cᴹ is Πᶜ Aᴹ Bᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) s → of Cᴹ Ψ γ x s → ∀ a (g : Good (here Aᴹ x) a) →
    of Bᴹ Ψ (_,_[_] {A = A} γ a refl) (whole {Aᴹ = Aᴹ} (x , g)) (app {A = A [ γ ]T} {B = B [ γ ↑ ]T} s (cong (_[ γ ]T) (fstω e)) a refl)
  use e Ψ γ x s sᴹ a g = carry (λ X e → (s : Tm (cube Ψ) (fst X [ γ ]T)) → of (snd X) Ψ γ x s →
      of Bᴹ Ψ (_,_[_] {A = A} γ a refl) (whole {Aᴹ = Aᴹ} (x , g)) (app {A = A [ γ ]T} {B = B [ γ ↑ ]T} s (cong (_[ γ ]T) (sym (fstω e))) a refl))
    (λ s (F : Funᶜ Aᴹ Bᴹ Ψ γ x s) → call F Ψ id a g) (symω e) s sᴹ

  use-shift : {C : Ty Γ i} {Cᴹ : Tyᴹ Γᴹ i C} (e : Cᴹ is Πᶜ Aᴹ Bᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) s (sᴹ : of Cᴹ Ψ γ x s) a (g : Good (here Aᴹ x) a) Φ (ρ : Φ ⇒ Ψ) →
    of-shift Bᴹ Ψ (_,_[_] {A = A} γ a refl) (whole {Aᴹ = Aᴹ} (x , g)) (app {A = A [ γ ]T} {B = B [ γ ↑ ]T} s (cong (_[ γ ]T) (fstω e)) a refl)
      (use {Cᴹ = Cᴹ} e Ψ γ x s sᴹ a g) Φ ρ
    ≡ use {Cᴹ = Cᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (s [ ρ ] refl) (of-shift Cᴹ Ψ γ x s sᴹ Φ ρ) (a [ ρ ] refl) (g ∣ᵍ ρ)
  use-shift refl Ψ γ x s sᴹ a g Φ ρ = call-shift sᴹ Ψ id a g Φ ρ

  applied : {C D : Ty Γ i} {t : Tm Γ C} {u : Tm Γ A} {Cᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} → Tmᴹ Γᴹ Cᴹ t → (e : Cᴹ is Πᶜ Aᴹ Bᴹ) (uᴹ : Tmᴹ Γᴹ Aᴹ u)
    (d : Dᴹ is Bᴹ [ one uᴹ refl ]ᶜ) → Tmᴹ Γᴹ Dᴹ (app t (fstω e) u (fstω d))
  applied {t = t} {u} {Cᴹ} {Dᴹ} tᴹ e uᴹ d = retype {t = app t (fstω e) u refl} {Aᴹ = Bᴹ [ one uᴹ refl ]ᶜ} {Bᴹ = Dᴹ} d (tm
    (λ Ψ γ x → use {Cᴹ = Cᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x) (u [ γ ] refl) (values uᴹ x))
    (λ Ψ γ x Φ ρ → trans (use-shift {Cᴹ = Cᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x) (u [ γ ] refl) (values uᴹ x) Φ ρ)
      (cong (λ v → use {Cᴹ = Cᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (t [ γ ∘ ρ ] refl) v (u [ γ ∘ ρ ] refl) (values uᴹ (x ∣ ρ))) (value-shift tᴹ Ψ γ x Φ ρ))))

  -- Equal functions are computable in the same way if their values are.
  same-calls : {s t : Tm Γ (Π A B)} (sᴹ : Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ) s) (tᴹ : Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ) t) (e : s ≡ t) →
    (∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) a (g : Good (here Aᴹ x ∥ ρ) a) →
      carry₀ (λ v _ → of Bᴹ Φ (_,_[_] {A = A} (γ ∘ ρ) a refl) (whole {Aᴹ = Aᴹ} ((x ∣ ρ) , g)) v) (call (value sᴹ Ψ γ x) Φ ρ a g)
        (cong (λ t → app {A = A [ γ ∘ ρ ]T} {B = B [ (γ ∘ ρ) ↑ ]T} (t [ γ ∘ ρ ] refl) refl a refl) e)
      ≡ call (value tᴹ Ψ γ x) Φ ρ a g) →
    _≡ω_ {A = Σω (Tm Γ (Π A B)) (Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ))} (s , sᴹ) (t , tᴹ)
  same-calls {s = s} sᴹ tᴹ refl h = with-term (tm-equal sᴹ tᴹ λ Ψ γ x → fun-equal (value sᴹ Ψ γ x) (value tᴹ Ψ γ x) (h Ψ γ x))
    where
    with-term : {u v : Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ) s} → u ≡ω v → _≡ω_ {A = Σω (Tm Γ (Π A B)) (Tmᴹ Γᴹ (Πᶜ Aᴹ Bᴹ))} (s , u) (s , v)
    with-term refl = refl

functions : Functions
functions = record
  { Πᴹ = Πᶜ
  ; lamᴹ = λ {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} tᴹ e → retype {Aᴹ = Πᶜ Aᴹ Bᴹ} e (lamᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ)
  ; appᴹ = λ {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} tᴹ e uᴹ a d → applied {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} tᴹ e uᴹ d
  ; Π[]ᴹ = λ l → refl
  ; lam[]ᴹ = λ { l refl refl e'' → refl }
  ; app[]ᴹ = λ { l refl a refl refl f b g → refl }
  ; Πβᴹ = λ { refl e' a refl → refl }
  ; Πηᴹ = λ {t = t} {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} {tᴹ = tᴹ} l e a d → same-calls {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} _ tᴹ Πη
      λ Ψ γ x Φ ρ a g → trans
        (cast-says {Aᴹ = Bᴹ [ up Aᴹ pᴹ l ]ᶜ [ one (newestᶜ {Aᴹ = Aᴹ}) refl ]ᶜ} {Bᴹ} d Φ _ (whole {Aᴹ = Aᴹ} ((x ∣ ρ) , g)) _ _)
        (sym (cong (λ (F : Funᶜ Aᴹ Bᴹ Φ (γ ∘ ρ) (x ∣ ρ) (t [ γ ∘ ρ ] refl)) → call F Φ id a g) (value-shift tᴹ Ψ γ x Φ ρ)))
  }
