import Cubes.Decisions

module Valued.SumRules (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Syntax.Sums
open import Syntax.SumOperations
open import Cubes.Base Variables
open import Cubes.Regions Variables using (true)
open import Cubes.Partial Variables using (Partly; is-known?; partial; known-value; partial-completion)
open import Cubes.Corners Variables decisions using (true-on-face)
open import Cubes.Kan Variables using (side)
open import Cubes.KanTypes Variables 
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Faces Variables using (faceᶜ; outᶜ)
open import Cubes.KanJoin Variables using (problem; joinᶜ)
open import Cubes.Joining Variables decisions
open import Cubes.PartialCarry Variables decisions
open import Cubes.PartialJoins Variables decisions
open import Cubes.Sums Variables using (either; from-inl; from-inr; inlᶜ; inrᶜ)
open import Cubes.CarriedSums Variables decisions
open import Cubes.JoinedSums Variables decisions
open import Cubes.SumMoves Variables decisions
open import Cubes.Heads Variables decisions
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Terms Variables using (same-with-values)
open import Valued.Sums Variables
open import Valued.SumType Variables decisions
open import Valued.SmallRules Variables decisions using (there-and-back)

-- The values of equal terms
equal-values : {Γ : Whole-con} {A : Whole-ty Γ i} {X Y : Whole-tm Γ A} (e : X ≡ω Y) → ∀ Ψ γ (x : Elem (Whole-con.val Γ) Ψ γ) (e' : Whole-tm.syn X [ γ ] refl ≡ Whole-tm.syn Y [ γ ] refl) →
  carry₀ (λ v _ → of (Whole-ty.val A) Ψ γ x v) (value (Whole-tm.val X) Ψ γ x) e' ≡ value (Whole-tm.val Y) Ψ γ x
equal-values refl Ψ γ x refl = refl

carried-with : ∀ {Γ Δ : Con} {A : Ty Γ i} (σ : Sub Δ Γ) (P : Tm Δ (A [ σ ]T) → Set (lev j)) {t u : Tm Γ A} (e : t ≡ u) (e' : t [ σ ] refl ≡ u [ σ ] refl) (x : P (t [ σ ] refl)) →
  carry₀ (λ v _ → P (v [ σ ] refl)) x e ≡ carry₀ (λ v _ → P v) x e'
carried-with σ P refl refl x = refl

sum-sides-known : ∀ {Ψ} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {t g} (O : SidesOf (partial (either L K)) t g) → (∀ Φ ρ f → is-known? (side (sides-at-face O) Φ ρ f) ≡ true) → all-sides-known {L = L} {K} O ≡ true
sum-sides-known O = true-on-face (along-at O) λ Φ ρ f → is-known? (side (sides-at-face O) Φ ρ f)

-- Equal elements of the sum come from equal elements of the first type.
opaque
  unfolding inlᵛ

  inl-sameᵛ : {A B : Tyᵛ Γᵛ i} {a a' : Tmᵛ Γᵛ A} → inlᵛ {A = A} {B} a refl ≡ω inlᵛ {A = A} {B} a' refl → a ≡ω a'
  inl-sameᵛ {Γᵛ} {i} {A = A} {B} {a} {a'} e = whole-tm (same-with-values {Aᴹ = Whole-ty.val A} _ _ (inl-same (same-terms e)) λ Ψ γ x →
    trans (carried-with {j = i} γ (holds (here (Whole-ty.val A) x) Ψ id) (inl-same (same-terms e)) (cong (λ t → t [ γ ] refl) (inl-same (same-terms e))) (value (Whole-tm.val a) Ψ γ x))
      (left-carried-along {L = here (Whole-ty.val A) x} {here (Whole-ty.val B) x} (Whole-tm.syn a [ γ ] refl) (values (Whole-tm.val a) x) (cong (λ t → t [ γ ] refl) (same-terms e)) {values (Whole-tm.val (inlᵛ {A = A} {B} a' refl)) x .Good.val Ψ id} {refl}
        (equal-values e Ψ γ x (cong (λ t → t [ γ ] refl) (same-terms e)))))

-- An element of the first type is carried in that type.
inl-carried : {Γᴹ : Conᴹ Γ} {A B : Ty (Γ ▷I) i} (Aᴷ : Tyᴷ (Γᴹ ▷Iᴹ) i A) (Bᴷ : Tyᴷ (Γᴹ ▷Iᴹ) i B) (r : Int Γ) (k : Unchanging (Sum A B) r) (h : Stays (sum-type Aᴷ Bᴷ) r) (c : Unchanging A r) (h' : Stays Aᴷ r)
  {a : Tm Γ (A [ ⟨ start ⟩I ]T)} (aᴹ : Tmᶜ Γᴹ (raw Aᴷ [ oneI startᴹ ]ᶜ) a) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) →
  carry₀ (λ t _ → Partly (either (here (raw Aᴷ [ oneI finishᴹ ]ᶜ) x) (here (raw Bᴷ [ oneI finishᴹ ]ᶜ) x)) (t [ γ ] refl)) (value (transpᶜ (sum-type Aᴷ Bᴷ) r k h (inlᶜ {Aᴹ = raw Aᴷ [ oneI startᴹ ]ᶜ} {raw Bᴷ [ oneI startᴹ ]ᶜ} aᴹ)) Ψ γ x) (transp-inl A B r k c a)
    ≡ known-value (from-inl (values (transpᶜ Aᴷ r c h' aᴹ) x))
inl-carried {i = i} {A = A} {B} Aᴷ Bᴷ r k h c h' {a} aᴹ Ψ γ x =
  trans (cong (λ v → carry₀ (λ t _ → At (t [ γ ] refl)) v (transp-inl A B r k c a)) (SumLine.carry-part-known {L = here (raw Aᴷ) (onward x)} {here (raw Bᴷ) (onward x)} (moves Aᴷ (Ψ +) (γ ↑I) (onward x)) (moves Bᴷ (Ψ +) (γ ↑I) (onward x)) Ψ id (r [ γ ]I) (unchanging-at {A = Sum A B} k γ) (λ Φ δ f → still-along (sym (moves-shift (sum-type Aᴷ Bᴷ) (Ψ +) (γ ↑I) (onward x) (Φ +) (δ ↑I))) id (h Φ (γ ∘ δ) (x ∣ δ) f)) (from-inl (values aᴹ x))))
    (trans (there-and-back {j = i} γ At {u = inl (transp A r c a refl) refl} (transp-inl A B r k c a) _ _)
      (cong (λ g → known-value (from-inl g)) (spread-val (values (transpᶜ Aᴷ r c h' aᴹ) x))))
  where
  At = Partly (either (here (raw Aᴷ [ oneI finishᴹ ]ᶜ) x) (here (raw Bᴷ [ oneI finishᴹ ]ᶜ) x))

opaque
  unfolding transpᵛ inlᵛ Sumᴷ

  transp-inlᵛ : (A B : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Sumᴷ A B) r) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) (a : Tmᵛ Γᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
    transpᵛ (Sumᴷ A B) r k (inlᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ} a refl) refl ≡ω inlᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ A r c a refl) refl
  transp-inlᵛ A B r k c c' a = whole-tm (same-with-values {Aᴹ = Whole-ty.val (Sumᵛ (type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ) (type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ))} _ _
    (transp-inl (Whole-kan.syn A) (Whole-kan.syn B) r (syn-unchanging {A = Sumᴷ A B} {r} k) (syn-unchanging {A = A} {r} c) (Whole-tm.syn a))
    (inl-carried (Whole-kan.val A) (Whole-kan.val B) r (syn-unchanging {A = Sumᴷ A B} {r} k) (val-stays {A = Sumᴷ A B} {r} k) (syn-unchanging {A = A} {r} c) (val-stays {A = A} {r} c) (Whole-tm.val a)))

-- It is composed in that type too.
inl-composed : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) (Bᴷ : Tyᴷ Γᴹ i B) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A}
  (uᴹ : Tmᶜ (faceᶜ (Γᴹ ▷Iᴹ) s) (raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ) u) (aᴹ : Tmᶜ Γᴹ (raw Aᴷ) a) → ∀ b bᴹ b' bᴹ' Ψ γ (x : Elem Γᴹ Ψ γ) →
  carry₀ (λ t _ → Partly (either (here (raw Aᴷ) x) (here (raw Bᴷ) x)) (t [ γ ] refl)) (value (joinᶜ (sum-type Aᴷ Bᴷ) {r} {s} c (inlᶜ {Aᴹ = raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} {raw Bᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} uᴹ) (inlᶜ {Aᴹ = raw Aᴷ} {raw Bᴷ} aᴹ) b bᴹ) Ψ γ x) (comp-inl A B {r} {s} c u a b)
    ≡ known-value (from-inl (values (joinᶜ Aᴷ {r} {s} c uᴹ aᴹ b' bᴹ') x))
inl-composed {i = i} {A = A} {B} Aᴷ Bᴷ {r} {s} c {u} {a} uᴹ aᴹ b bᴹ b' bᴹ' Ψ γ x =
  trans (cong (λ v → carry₀ (λ t _ → At (t [ γ ] refl)) v (comp-inl A B {r} {s} c u a b)) (trans (SumJoin.join-part-known {L = here (raw Aᴷ) x} {here (raw Bᴷ) x} M N Ψ id (from-inl (values aᴹ x)) O)
      (joined-for-good (partial (either (here (raw Aᴷ) x) (here (raw Bᴷ) x))) (partial-completion (either (here (raw Aᴷ) x) (here (raw Bᴷ) x))) (for-left {L = here (raw Aᴷ) x} {here (raw Bᴷ) x} M N (values aᴹ x)) Ψ id O (sum-sides-known {L = here (raw Aᴷ) x} {here (raw Bᴷ) x} O λ _ _ _ → refl))))
    (trans (there-and-back {j = i} γ At {u = inl (comp {A = A} {r} {s} c u a b' refl) refl} (comp-inl A B {r} {s} c u a b) _ _)
      (cong (λ g → known-value (from-inl g)) (spread-val (values (joinᶜ Aᴷ {r} {s} c uᴹ aᴹ b' bᴹ') x))))
  where
  At = Partly (either (here (raw Aᴷ) x) (here (raw Bᴷ) x))
  M = moves Aᴷ Ψ γ x
  N = moves Bᴷ Ψ γ x
  O = its-sides (problem (sum-type Aᴷ Bᴷ) {r} {s} c (inlᶜ {Aᴹ = raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} {raw Bᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} uᴹ) (inlᶜ {Aᴹ = raw Aᴷ} {raw Bᴷ} aᴹ) b bᴹ x)

opaque
  unfolding compᵛ inlᵛ Sumᴷ

  comp-inlᵛ : (A B : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of A))
    (b : Starts (Sumᴷ A B) {r} {s} c (inlᵛ {A = type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inlᵛ {A = type-of A} {type-of B} a refl)) →
    compᵛ (Sumᴷ A B) {r} {s} c (inlᵛ {A = type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inlᵛ {A = type-of A} {type-of B} a refl) b refl ≡ω inlᵛ {A = type-of A} {type-of B} (compᵛ A {r} {s} c u a (inl-sameᵛ {A = type-of A [ pFᵛ {r = r} ]ᵛᵀ} {type-of B [ pFᵛ {r = r} ]ᵛᵀ} {a [ pFᵛ {r = r} ]ᵛ refl} {u [ sides-startᵛ {r = r} {s} c ]ᵛ refl} b) refl) refl
  comp-inlᵛ A B {r} {s} c u a b = whole-tm (same-with-values {Aᴹ = Whole-ty.val (Sumᵛ (type-of A) (type-of B))} _ _
    (comp-inl (Whole-kan.syn A) (Whole-kan.syn B) {r} {s} c (Whole-tm.syn u) (Whole-tm.syn a) (same-terms b))
    (inl-composed (Whole-kan.val A) (Whole-kan.val B) {r} {s} c (Whole-tm.val u) (Whole-tm.val a) (same-terms b) (tm-parts b)
      (same-terms (inl-sameᵛ {A = type-of A [ pFᵛ {r = r} ]ᵛᵀ} {type-of B [ pFᵛ {r = r} ]ᵛᵀ} {a [ pFᵛ {r = r} ]ᵛ refl} {u [ sides-startᵛ {r = r} {s} c ]ᵛ refl} b)) (tm-parts (inl-sameᵛ {A = type-of A [ pFᵛ {r = r} ]ᵛᵀ} {type-of B [ pFᵛ {r = r} ]ᵛᵀ} {a [ pFᵛ {r = r} ]ᵛ refl} {u [ sides-startᵛ {r = r} {s} c ]ᵛ refl} b))))

-- Equal elements of the sum come from equal elements of the second type.
opaque
  unfolding inrᵛ

  inr-sameᵛ : {A B : Tyᵛ Γᵛ i} {a a' : Tmᵛ Γᵛ B} → inrᵛ {A = A} {B} a refl ≡ω inrᵛ {A = A} {B} a' refl → a ≡ω a'
  inr-sameᵛ {Γᵛ} {i} {A = A} {B} {a} {a'} e = whole-tm (same-with-values {Aᴹ = Whole-ty.val B} _ _ (inr-same (same-terms e)) λ Ψ γ x →
    trans (carried-with {j = i} γ (holds (here (Whole-ty.val B) x) Ψ id) (inr-same (same-terms e)) (cong (λ t → t [ γ ] refl) (inr-same (same-terms e))) (value (Whole-tm.val a) Ψ γ x))
      (right-carried-along {L = here (Whole-ty.val A) x} {here (Whole-ty.val B) x} (Whole-tm.syn a [ γ ] refl) (values (Whole-tm.val a) x) (cong (λ t → t [ γ ] refl) (same-terms e)) {values (Whole-tm.val (inrᵛ {A = A} {B} a' refl)) x .Good.val Ψ id} {refl}
        (equal-values e Ψ γ x (cong (λ t → t [ γ ] refl) (same-terms e)))))

-- An element of the second type is carried in that type.
inr-carried : {Γᴹ : Conᴹ Γ} {A B : Ty (Γ ▷I) i} (Aᴷ : Tyᴷ (Γᴹ ▷Iᴹ) i A) (Bᴷ : Tyᴷ (Γᴹ ▷Iᴹ) i B) (r : Int Γ) (k : Unchanging (Sum A B) r) (h : Stays (sum-type Aᴷ Bᴷ) r) (c : Unchanging B r) (h' : Stays Bᴷ r)
  {a : Tm Γ (B [ ⟨ start ⟩I ]T)} (aᴹ : Tmᶜ Γᴹ (raw Bᴷ [ oneI startᴹ ]ᶜ) a) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) →
  carry₀ (λ t _ → Partly (either (here (raw Aᴷ [ oneI finishᴹ ]ᶜ) x) (here (raw Bᴷ [ oneI finishᴹ ]ᶜ) x)) (t [ γ ] refl)) (value (transpᶜ (sum-type Aᴷ Bᴷ) r k h (inrᶜ {Aᴹ = raw Aᴷ [ oneI startᴹ ]ᶜ} {raw Bᴷ [ oneI startᴹ ]ᶜ} aᴹ)) Ψ γ x) (transp-inr A B r k c a)
    ≡ known-value (from-inr (values (transpᶜ Bᴷ r c h' aᴹ) x))
inr-carried {i = i} {A = A} {B} Aᴷ Bᴷ r k h c h' {a} aᴹ Ψ γ x =
  trans (cong (λ v → carry₀ (λ t _ → At (t [ γ ] refl)) v (transp-inr A B r k c a)) (SumLine.carry-part-known {L = here (raw Aᴷ) (onward x)} {here (raw Bᴷ) (onward x)} (moves Aᴷ (Ψ +) (γ ↑I) (onward x)) (moves Bᴷ (Ψ +) (γ ↑I) (onward x)) Ψ id (r [ γ ]I) (unchanging-at {A = Sum A B} k γ) (λ Φ δ f → still-along (sym (moves-shift (sum-type Aᴷ Bᴷ) (Ψ +) (γ ↑I) (onward x) (Φ +) (δ ↑I))) id (h Φ (γ ∘ δ) (x ∣ δ) f)) (from-inr (values aᴹ x))))
    (trans (there-and-back {j = i} γ At {u = inr (transp B r c a refl) refl} (transp-inr A B r k c a) _ _)
      (cong (λ g → known-value (from-inr g)) (spread-val (values (transpᶜ Bᴷ r c h' aᴹ) x))))
  where
  At = Partly (either (here (raw Aᴷ [ oneI finishᴹ ]ᶜ) x) (here (raw Bᴷ [ oneI finishᴹ ]ᶜ) x))

opaque
  unfolding transpᵛ inrᵛ Sumᴷ

  transp-inrᵛ : (A B : Kan (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (k : Unchangingᵛ (Sumᴷ A B) r) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) (a : Tmᵛ Γᵛ (type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
    transpᵛ (Sumᴷ A B) r k (inrᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ} a refl) refl ≡ω inrᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ B r c' a refl) refl
  transp-inrᵛ A B r k c c' a = whole-tm (same-with-values {Aᴹ = Whole-ty.val (Sumᵛ (type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ) (type-of B [ ⟨ finish ⟩Iᵛ ]ᵛᵀ))} _ _
    (transp-inr (Whole-kan.syn A) (Whole-kan.syn B) r (syn-unchanging {A = Sumᴷ A B} {r} k) (syn-unchanging {A = B} {r} c') (Whole-tm.syn a))
    (inr-carried (Whole-kan.val A) (Whole-kan.val B) r (syn-unchanging {A = Sumᴷ A B} {r} k) (val-stays {A = Sumᴷ A B} {r} k) (syn-unchanging {A = B} {r} c') (val-stays {A = B} {r} c') (Whole-tm.val a)))

-- It is composed in that type too.
inr-composed : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) (Bᴷ : Tyᴷ Γᴹ i B) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (Γ ▷I ▷F s) (B [ pI ∘ pF ]T)} {a : Tm Γ B}
  (uᴹ : Tmᶜ (faceᶜ (Γᴹ ▷Iᴹ) s) (raw Bᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ) u) (aᴹ : Tmᶜ Γᴹ (raw Bᴷ) a) → ∀ b bᴹ b' bᴹ' Ψ γ (x : Elem Γᴹ Ψ γ) →
  carry₀ (λ t _ → Partly (either (here (raw Aᴷ) x) (here (raw Bᴷ) x)) (t [ γ ] refl)) (value (joinᶜ (sum-type Aᴷ Bᴷ) {r} {s} c (inrᶜ {Aᴹ = raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} {raw Bᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} uᴹ) (inrᶜ {Aᴹ = raw Aᴷ} {raw Bᴷ} aᴹ) b bᴹ) Ψ γ x) (comp-inr A B {r} {s} c u a b)
    ≡ known-value (from-inr (values (joinᶜ Bᴷ {r} {s} c uᴹ aᴹ b' bᴹ') x))
inr-composed {i = i} {A = A} {B} Aᴷ Bᴷ {r} {s} c {u} {a} uᴹ aᴹ b bᴹ b' bᴹ' Ψ γ x =
  trans (cong (λ v → carry₀ (λ t _ → At (t [ γ ] refl)) v (comp-inr A B {r} {s} c u a b)) (trans (SumJoin.join-part-known {L = here (raw Aᴷ) x} {here (raw Bᴷ) x} M N Ψ id (from-inr (values aᴹ x)) O)
      (joined-for-good (partial (either (here (raw Aᴷ) x) (here (raw Bᴷ) x))) (partial-completion (either (here (raw Aᴷ) x) (here (raw Bᴷ) x))) (for-right {L = here (raw Aᴷ) x} {here (raw Bᴷ) x} M N (values aᴹ x)) Ψ id O (sum-sides-known {L = here (raw Aᴷ) x} {here (raw Bᴷ) x} O λ _ _ _ → refl))))
    (trans (there-and-back {j = i} γ At {u = inr (comp {A = B} {r} {s} c u a b' refl) refl} (comp-inr A B {r} {s} c u a b) _ _)
      (cong (λ g → known-value (from-inr g)) (spread-val (values (joinᶜ Bᴷ {r} {s} c uᴹ aᴹ b' bᴹ') x))))
  where
  At = Partly (either (here (raw Aᴷ) x) (here (raw Bᴷ) x))
  M = moves Aᴷ Ψ γ x
  N = moves Bᴷ Ψ γ x
  O = its-sides (problem (sum-type Aᴷ Bᴷ) {r} {s} c (inrᶜ {Aᴹ = raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} {raw Bᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} uᴹ) (inrᶜ {Aᴹ = raw Aᴷ} {raw Bᴷ} aᴹ) b bᴹ x)

opaque
  unfolding compᵛ inrᵛ Sumᴷ

  comp-inrᵛ : (A B : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of B))
    (b : Starts (Sumᴷ A B) {r} {s} c (inrᵛ {A = type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inrᵛ {A = type-of A} {type-of B} a refl)) →
    compᵛ (Sumᴷ A B) {r} {s} c (inrᵛ {A = type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {type-of B [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u refl) (inrᵛ {A = type-of A} {type-of B} a refl) b refl ≡ω inrᵛ {A = type-of A} {type-of B} (compᵛ B {r} {s} c u a (inr-sameᵛ {A = type-of A [ pFᵛ {r = r} ]ᵛᵀ} {type-of B [ pFᵛ {r = r} ]ᵛᵀ} {a [ pFᵛ {r = r} ]ᵛ refl} {u [ sides-startᵛ {r = r} {s} c ]ᵛ refl} b) refl) refl
  comp-inrᵛ A B {r} {s} c u a b = whole-tm (same-with-values {Aᴹ = Whole-ty.val (Sumᵛ (type-of A) (type-of B))} _ _
    (comp-inr (Whole-kan.syn A) (Whole-kan.syn B) {r} {s} c (Whole-tm.syn u) (Whole-tm.syn a) (same-terms b))
    (inr-composed (Whole-kan.val A) (Whole-kan.val B) {r} {s} c (Whole-tm.val u) (Whole-tm.val a) (same-terms b) (tm-parts b)
      (same-terms (inr-sameᵛ {A = type-of A [ pFᵛ {r = r} ]ᵛᵀ} {type-of B [ pFᵛ {r = r} ]ᵛᵀ} {a [ pFᵛ {r = r} ]ᵛ refl} {u [ sides-startᵛ {r = r} {s} c ]ᵛ refl} b)) (tm-parts (inr-sameᵛ {A = type-of A [ pFᵛ {r = r} ]ᵛᵀ} {type-of B [ pFᵛ {r = r} ]ᵛᵀ} {a [ pFᵛ {r = r} ]ᵛ refl} {u [ sides-startᵛ {r = r} {s} c ]ᵛ refl} b))))

