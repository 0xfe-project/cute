module Moving.Whole (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Model.Sorts using (Σω; _,_)
open import Cubes.KanTypes Variables using (Tyᴷ; raw)
open import Moving.Base Variables
open import Valued.Contexts Variables using (Whole-con; Whole-sub; Whole-ty; Whole-tm; both)
open import Valued.Moves Variables using (Whole-kan; both)

-- A context, a substitution, a type or a term, put together with its value
with-con : Conᴹ Γ → Whole-con
with-con Γᴹ = both _ Γᴹ

with-sub : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → Whole-sub (with-con Δᴹ) (with-con Γᴹ)
with-sub σᴹ = both _ σᴹ

with-kan : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Whole-kan (with-con Γᴹ) i
with-kan Aᴷ = both _ Aᴷ

with-ty : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → Whole-ty (with-con Γᴹ) i
with-ty Aᴷ = both _ (raw Aᴷ)

-- Equal types are equal together with their contexts.
kan-is : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴷ : Tyᴹ Γᴹ i A} {Bᴷ : Tyᴹ Γᴹ i B} → Bᴷ is Aᴷ → _≡ω_ {A = Whole-kan (with-con Γᴹ) i} (with-kan Bᴷ) (with-kan Aᴷ)
kan-is refl = refl

ty-is : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴷ : Tyᴹ Γᴹ i A} {Bᴷ : Tyᴹ Γᴹ i B} → Bᴷ is Aᴷ → _≡ω_ {A = Whole-ty (with-con Γᴹ) i} (with-ty Bᴷ) (with-ty Aᴷ)
ty-is refl = refl

value-of : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴷ : Tyᴹ Γᴹ i A} {t : Tm Γ A} {x y : Tmᴹ Γᴹ Aᴷ t} → _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Aᴷ)} (both t x) (both t y) → x ≡ω y
value-of refl = refl

parts-of : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴷ : Tyᴹ Γᴹ i A} {x y : Whole-tm (with-con Γᴹ) (with-ty Aᴷ)} → x ≡ω y → _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴷ)} (_ , Whole-tm.val x) (_ , Whole-tm.val y)
parts-of refl = refl
