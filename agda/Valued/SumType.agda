open import Cubes.Decisions

module Valued.SumType (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Sums
open import Syntax.Kan
open import Syntax.SumOperations
open import Cubes.Base
open import Cubes.Forms
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves
open import Valued.Joins
open import Valued.Cubes
open import Valued.Operations
open import Cubes.KanTypes using (Keeps)
open import Valued.Sums
open import Valued.SumViews using (View; from-left; from-right; viewᵛ; one-view; moved-view)
open import Valued.SumSides decisions using (left-sides; left-start; sides-left; right-sides; right-start; sides-right)
open import Valued.Lines decisions
open import Valued.Packing
open import Valued.Kept decisions
open import Valued.Packed decisions

plain-carry-inl : {A B : Ty (Γ ▷I) i} {r : Int Γ} (c' : Unchanging A r) {a : Tm Γ (A [ ⟨ start ⟩I ]T)} {t : Tm Γ (Sum A B [ ⟨ start ⟩I ]T)} → inl a refl ≡ t → (c : Unchanging (Sum A B) r) →
  inl {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ]T} (transp A r c' a refl) refl ≡ transp (Sum A B) r c t refl
plain-carry-inl {A = A} {B} {r} c' {a} refl c = sym (transp-inl A B r c c' a)

plain-join-inl : {A B : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) {v : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {u : Tm (Γ ▷I ▷F s) (Sum A B [ pI ∘ pF ]T)} {a : Tm Γ A} {t : Tm Γ (Sum A B)} →
  inl v refl ≡ u → inl a refl ≡ t → (b' : a [ pF {r = r} ] refl ≡ v [ sides-start c ] refl) (b : t [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) →
  inl {A = A} {B} (comp {A = A} {r} {s} c v a b' refl) refl ≡ comp {A = Sum A B} {r} {s} c u t b refl
plain-join-inl {A = A} {B} {r} {s} c {v} {a = a} refl refl b' b = sym (comp-inl A B {r} {s} c v a b)

inl-same-type : {A A' B B' : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A'} {u : Tmᵛ Γᵛ A} → A' ≡ω A → B' ≡ω B → (e : A' ≡ω A) → t ≡ω u [ idᵛ ]ᵛ e → (e' : Sumᵛ A' B' ≡ω Sumᵛ A B) →
  inlᵛ {A = A'} {B'} t refl ≡ω inlᵛ {A = A} {B} u refl [ idᵛ ]ᵛ e'
inl-same-type refl refl e refl e' = refl

plain-carry-inr : {A B : Ty (Γ ▷I) i} {r : Int Γ} (c' : Unchanging B r) {a : Tm Γ (B [ ⟨ start ⟩I ]T)} {t : Tm Γ (Sum A B [ ⟨ start ⟩I ]T)} → inr a refl ≡ t → (c : Unchanging (Sum A B) r) →
  inr {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ]T} (transp B r c' a refl) refl ≡ transp (Sum A B) r c t refl
plain-carry-inr {A = A} {B} {r} c' {a} refl c = sym (transp-inr A B r c c' a)

plain-join-inr : {A B : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) {v : Tm (Γ ▷I ▷F s) (B [ pI ∘ pF ]T)} {u : Tm (Γ ▷I ▷F s) (Sum A B [ pI ∘ pF ]T)} {a : Tm Γ B} {t : Tm Γ (Sum A B)} →
  inr v refl ≡ u → inr a refl ≡ t → (b' : a [ pF {r = r} ] refl ≡ v [ sides-start c ] refl) (b : t [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) →
  inr {A = A} {B} (comp {A = B} {r} {s} c v a b' refl) refl ≡ comp {A = Sum A B} {r} {s} c u t b refl
plain-join-inr {A = A} {B} {r} {s} c {v} {a = a} refl refl b' b = sym (comp-inr A B {r} {s} c v a b)

inr-same-type : {A A' B B' : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ B'} {u : Tmᵛ Γᵛ B} → A' ≡ω A → B' ≡ω B → (e : B' ≡ω B) → t ≡ω u [ idᵛ ]ᵛ e → (e' : Sumᵛ A' B' ≡ω Sumᵛ A B) →
  inrᵛ {A = A'} {B'} t refl ≡ω inrᵛ {A = A} {B} u refl [ idᵛ ]ᵛ e'
inr-same-type refl refl e refl e' = refl

-- Both types stay the same along a line.
record Both (P Q : Prop) : Prop where
  constructor both
  field
    fst : P
    snd : Q
open Both

module _ {Φ : Cube} (A B : Kan (yoᵛ Φ ▷Iᵛ) i) (r : Int (cube Φ)) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) where
  private
    Aˢ = type-of A
    Bˢ = type-of B

  carryˢ : {t : Tmᵛ (yoᵛ Φ) (Sumᵛ Aˢ Bˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} → View (Aˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ) (Bˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ) t → Tmᵛ (yoᵛ Φ) (Sumᵛ Aˢ Bˢ [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
  carryˢ (from-left a e) = inlᵛ {A = Aˢ [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {Bˢ [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ A r c a refl) refl
  carryˢ (from-right a e) = inrᵛ {A = Aˢ [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {Bˢ [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} (transpᵛ B r c' a refl) refl

  carryˢ-syn : {t : Tmᵛ (yoᵛ Φ) (Sumᵛ Aˢ Bˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} (v : View (Aˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ) (Bˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ) t) (d : Unchanging (Sum ⌊ Aˢ ⌋ᵀ ⌊ Bˢ ⌋ᵀ) r) →
    ⌊ carryˢ v ⌋ᵗ ≡ transp (Sum ⌊ Aˢ ⌋ᵀ ⌊ Bˢ ⌋ᵀ) r d ⌊ t ⌋ᵗ refl
  carryˢ-syn (from-left a e) d = plain-carry-inl (syn-unchanging {A = A} {r} c) (same-terms e) d
  carryˢ-syn (from-right a e) d = plain-carry-inr (syn-unchanging {A = B} {r} c') (same-terms e) d

  carryˢ-reached : {t : Tmᵛ (yoᵛ Φ) (Sumᵛ Aˢ Bˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} (v : View (Aˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ) (Bˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ) t) → r ≡ finish →
    (e : Sumᵛ Aˢ Bˢ [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Sumᵛ Aˢ Bˢ [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → carryˢ v ≡ω t [ idᵛ ]ᵛ e
  carryˢ-reached (from-left a refl) f e = inl-same-type {u = a} (unchangedᵛ {A = A} {r} c f) (unchangedᵛ {A = B} {r} c' f) (unchangedᵛ {A = A} {r} c f) (transp-reachedᵛ {A = A} {r} f) e
  carryˢ-reached (from-right a refl) f e = inr-same-type {u = a} (unchangedᵛ {A = A} {r} c f) (unchangedᵛ {A = B} {r} c' f) (unchangedᵛ {A = B} {r} c' f) (transp-reachedᵛ {A = B} {r} f) e

carryˢ-moved : {Φ Φ' : Cube} (A B : Kan (yoᵛ Φ ▷Iᵛ) i) (r : Int (cube Φ)) (c : Unchangingᵛ A r) (c' : Unchangingᵛ B r) {t : Tmᵛ (yoᵛ Φ) (Sumᵛ (type-of A) (type-of B) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)}
  (v : View (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ) (type-of B [ ⟨ start ⟩Iᵛ ]ᵛᵀ) t) (δ : Φ' ⇒ Φ) (d : Unchangingᵛ (A [ onᵛ δ ↑Iᵛ ]ᴷᵛ) (r [ δ ]I)) (d' : Unchangingᵛ (B [ onᵛ δ ↑Iᵛ ]ᴷᵛ) (r [ δ ]I))
  (w : View (type-of A [ onᵛ {yoᵛ Φ'} δ ,Iᵛ start ]ᵛᵀ) (type-of B [ onᵛ {yoᵛ Φ'} δ ,Iᵛ start ]ᵛᵀ) (t [ onᵛ δ ]ᵛ refl)) →
  carryˢ A B r c c' v [ onᵛ δ ]ᵛ refl ≡ω carryˢ (A [ onᵛ δ ↑Iᵛ ]ᴷᵛ) (B [ onᵛ δ ↑Iᵛ ]ᴷᵛ) (r [ δ ]I) d d' w
carryˢ-moved {Φ = Φ} {Φ'} A B r c c' v δ d d' w = transω (by v) (congω (carryˢ (A [ onᵛ δ ↑Iᵛ ]ᴷᵛ) (B [ onᵛ δ ↑Iᵛ ]ᴷᵛ) (r [ δ ]I) d d') (one-view (moved-view v (onᵛ δ)) w))
  where
  by : ∀ v → carryˢ A B r c c' v [ onᵛ δ ]ᵛ refl ≡ω carryˢ (A [ onᵛ δ ↑Iᵛ ]ᴷᵛ) (B [ onᵛ δ ↑Iᵛ ]ᴷᵛ) (r [ δ ]I) d d' (moved-view v (onᵛ δ))
  by (from-left a e) = refl
  by (from-right a e) = refl

module _ {Φ : Cube} (A B : Kan (yoᵛ Φ) i) {r : Int (cube Φ)} {s : Int (cube Φ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (Sumᵛ (type-of A) (type-of B) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) where
  private
    Aˢ = type-of A
    Bˢ = type-of B

  joinˢ : {t : Tmᵛ (yoᵛ Φ) (Sumᵛ Aˢ Bˢ)} → t [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl → View Aˢ Bˢ t → Tmᵛ (yoᵛ Φ) (Sumᵛ Aˢ Bˢ)
  joinˢ b (from-left a e) = inlᵛ {A = Aˢ} {Bˢ} (compᵛ A {r} {s} c (left-sides Aˢ Bˢ {r} {s} c u a b') a (left-start Aˢ Bˢ {r} {s} c u a b') refl) refl
    where b' = transω (moved-terms (pFᵛ {r = r}) e) b
  joinˢ b (from-right a e) = inrᵛ {A = Aˢ} {Bˢ} (compᵛ B {r} {s} c (right-sides Aˢ Bˢ {r} {s} c u a b') a (right-start Aˢ Bˢ {r} {s} c u a b') refl) refl
    where b' = transω (moved-terms (pFᵛ {r = r}) e) b

  joinˢ-syn : {t : Tmᵛ (yoᵛ Φ) (Sumᵛ Aˢ Bˢ)} (b : t [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (v : View Aˢ Bˢ t) (b' : ⌊ t ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) →
    ⌊ joinˢ b v ⌋ᵗ ≡ comp {A = Sum ⌊ Aˢ ⌋ᵀ ⌊ Bˢ ⌋ᵀ} {r} {s} c ⌊ u ⌋ᵗ ⌊ t ⌋ᵗ b' refl
  joinˢ-syn b (from-left a e) b' = plain-join-inl {r = r} {s} c (same-terms (sides-left Aˢ Bˢ {r} {s} c u a (transω (moved-terms (pFᵛ {r = r}) e) b))) (same-terms e) _ b'
  joinˢ-syn b (from-right a e) b' = plain-join-inr {r = r} {s} c (same-terms (sides-right Aˢ Bˢ {r} {s} c u a (transω (moved-terms (pFᵛ {r = r}) e) b))) (same-terms e) _ b'

  joinˢ-reached : {t : Tmᵛ (yoᵛ Φ) (Sumᵛ Aˢ Bˢ)} (b : t [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (v : View Aˢ Bˢ t) (f : r ≡ finish) →
    joinˢ b v ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joinˢ-reached b (from-left a e) f = transω (congω (λ w → inlᵛ {A = Aˢ} {Bˢ} w refl) (comp-reachedᵛ {A = A} {r} {s} f)) (moved-terms (sides-finishᵛ {r = r} {s} c f) (sides-left Aˢ Bˢ {r} {s} c u a (transω (moved-terms (pFᵛ {r = r}) e) b)))
  joinˢ-reached b (from-right a e) f = transω (congω (λ w → inrᵛ {A = Aˢ} {Bˢ} w refl) (comp-reachedᵛ {A = B} {r} {s} f)) (moved-terms (sides-finishᵛ {r = r} {s} c f) (sides-right Aˢ Bˢ {r} {s} c u a (transω (moved-terms (pFᵛ {r = r}) e) b)))

joinˢ-moved : (A B : Kan (yoᵛ Φ) i) {r : Int (cube Φ)} {s : Int (cube Φ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (Sumᵛ (type-of A) (type-of B) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ))
  {t : Tmᵛ (yoᵛ Φ) (Sumᵛ (type-of A) (type-of B))} (b : t [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (v : View (type-of A) (type-of B) t) (δ : Φ' ⇒ Φ) (b' : _)
  (w : View (type-of A [ onᵛ δ ]ᵛᵀ) (type-of B [ onᵛ δ ]ᵛᵀ) (t [ onᵛ δ ]ᵛ refl)) →
  joinˢ A B {r} {s} c u b v [ onᵛ δ ]ᵛ refl ≡ω joinˢ (A [ onᵛ δ ]ᴷᵛ) (B [ onᵛ δ ]ᴷᵛ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (onᵛ δ ↑Iᵛ) ]ᵛ refl) b' w
joinˢ-moved A B {r} {s} c u b v δ b' w = transω (by v) (congω (joinˢ (A [ onᵛ δ ]ᴷᵛ) (B [ onᵛ δ ]ᴷᵛ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (onᵛ δ ↑Iᵛ) ]ᵛ refl) b') (one-view (moved-view v (onᵛ δ)) w))
  where
  by : ∀ v → joinˢ A B {r} {s} c u b v [ onᵛ δ ]ᵛ refl ≡ω joinˢ (A [ onᵛ δ ]ᴷᵛ) (B [ onᵛ δ ]ᴷᵛ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (onᵛ δ ↑Iᵛ) ]ᵛ refl) b' (moved-view v (onᵛ δ))
  by (from-left a e) = refl
  by (from-right a e) = refl

-- The type of sums over a cube, with its operations
module _ (A B : Kan (yoᵛ Ψ) i) where
  private
    line : Kan (yoᵛ Ψ) i → (ρ : (Φ +) ⇒ Ψ) → Kan (yoᵛ Φ ▷Iᵛ) i
    line {Φ = Φ} X ρ = X [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ

    first-stays : ∀ {Φ} (ρ : (Φ +) ⇒ Ψ) (r : Int (cube Φ)) → (∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Both (Same-typeᵛ A Φ' (ρ ∘ (δ ↑I))) (Same-typeᵛ B Φ' (ρ ∘ (δ ↑I)))) → Unchangingᵛ (line A ρ) r
    first-stays ρ r h = same-type-lines A ρ r λ Φ' δ f → fst (h Φ' δ f)

    second-stays : ∀ {Φ} (ρ : (Φ +) ⇒ Ψ) (r : Int (cube Φ)) → (∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Both (Same-typeᵛ A Φ' (ρ ∘ (δ ↑I))) (Same-typeᵛ B Φ' (ρ ∘ (δ ↑I)))) → Unchangingᵛ (line B ρ) r
    second-stays ρ r h = same-type-lines B ρ r λ Φ' δ f → snd (h Φ' δ f)

    same-sums : {X X' Y Y' : Kan Γᵛ i} → X ≡ω X' → Y ≡ω Y' → Sumᵛ (type-of X) (type-of Y) ≡ω Sumᵛ (type-of X') (type-of Y')
    same-sums refl refl = refl

  sum-operations : Operations (Sumᵛ (type-of A) (type-of B))
  built sum-operations Φ ρ = sums (⌊ type-of A ⌋ᵀ [ ρ ]T) (⌊ type-of B ⌋ᵀ [ ρ ]T)
  stays sum-operations Φ ρ = Both (Same-typeᵛ A Φ ρ) (Same-typeᵛ B Φ ρ)
  stays-shift sum-operations Φ ρ e Φ' δ k = both (same-type-shift A Φ ρ (fst e) Φ' δ k) (same-type-shift B Φ ρ (snd e) Φ' δ k)
  stays-const sum-operations Φ ρ = both refl refl
  stays-type sum-operations Φ ρ e = same-sums {X = A [ onᵛ ρ ]ᴷᵛ} {A [ onᵛ (ρ ∘ ⟨ start ⟩I ∘ pI) ]ᴷᵛ} {B [ onᵛ ρ ]ᴷᵛ} {B [ onᵛ (ρ ∘ ⟨ start ⟩I ∘ pI) ]ᴷᵛ} (fst e) (snd e)
  carriedᵒ sum-operations Φ ρ r h t = carryˢ (line A ρ) (line B ρ) r (first-stays ρ r h) (second-stays ρ r h) (viewᵛ t)
  carried-syn sum-operations Φ ρ r h t c = carryˢ-syn (line A ρ) (line B ρ) r (first-stays ρ r h) (second-stays ρ r h) (viewᵛ t) c
  carried-shift sum-operations Φ ρ r h t Φ' δ = carryˢ-moved (line A ρ) (line B ρ) r (first-stays ρ r h) (second-stays ρ r h) (viewᵛ t) δ _ _ (viewᵛ (t [ onᵛ δ ]ᵛ refl))
  carried-reached sum-operations Φ ρ r h t f e = carryˢ-reached (line A ρ) (line B ρ) r (first-stays ρ r h) (second-stays ρ r h) (viewᵛ t) f e
  joinedᵒ sum-operations Φ ρ {r} {s} c u a b = joinˢ (A [ onᵛ ρ ]ᴷᵛ) (B [ onᵛ ρ ]ᴷᵛ) {r} {s} c u b (viewᵛ a)
  joined-syn sum-operations Φ ρ {r} {s} c u a b b' = joinˢ-syn (A [ onᵛ ρ ]ᴷᵛ) (B [ onᵛ ρ ]ᴷᵛ) {r} {s} c u b (viewᵛ a) b'
  joined-shift sum-operations Φ ρ {r} {s} c u a b Φ' δ b' = joinˢ-moved (A [ onᵛ ρ ]ᴷᵛ) (B [ onᵛ ρ ]ᴷᵛ) {r} {s} c u b (viewᵛ a) δ b' (viewᵛ (a [ onᵛ δ ]ᵛ refl))
  joined-reached sum-operations Φ ρ {r} {s} c u a b f = joinˢ-reached (A [ onᵛ ρ ]ᴷᵛ) (B [ onᵛ ρ ]ᴷᵛ) {r} {s} c u b (viewᵛ a) f

sum-keeps : (A B : Kan (yoᵛ Ψ) i) → Keeps (moves-from (sum-operations A B))
sum-keeps A B Φ ρ h = both-same (fst h) (snd h)
  where
  both-same : ∀ {Ψ i} {A A' B B' : Kan (yoᵛ Ψ) i} → A ≡ω A' → B ≡ω B' → moving-by (sum-operations A B) ≡ moving-by (sum-operations A' B')
  both-same refl refl = refl

-- The type of sums, with its operations
opaque
  Sumᴷ : Kan Γᵛ i → Kan Γᵛ i → Kan Γᵛ i
  Sumᴷ A B = pack (packed (Sumᵛ (type-of A) (type-of B)) (λ Ψ σ → moves-from (sum-operations (A [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ))) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ → sum-keeps (A [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) Φ ρ))

  Sumᴷ-[] : (A B : Kan Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → Sumᴷ A B [ σ ]ᴷᵛ ≡ω Sumᴷ (A [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ)
  Sumᴷ-[] A B σ = refl

  Sumᴷ-type : {A B : Kan Γᵛ i} → type-of (Sumᴷ A B) ≡ω Sumᵛ (type-of A) (type-of B)
  Sumᴷ-type = refl
  Sumᴷ[] : {A B : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Sumᴷ A B [ σ ]ᴷᵛ ≡ω Sumᴷ (A [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ)
  Sumᴷ[] = refl
{-# REWRITE Sumᴷ-type Sumᴷ[] #-}

-- Its operations over a cube are the ones it is given with.
opaque
  unfolding Sumᴷ

  sum-moves : (A B : Kan (yoᵛ Ψ) i) → movesᵛ (Sumᴷ A B) ≡ moves-from (sum-operations A B)
  sum-moves A B = moves-pack _
