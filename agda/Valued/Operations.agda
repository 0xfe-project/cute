module Valued.Operations (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Kan Variables hiding (sides)
open import Cubes.Forms using (Form)
open import Cubes.KanTypes Variables using (Moving; moving; Keeps)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Cubes.Regions Variables using (Region; covers; _∣ʳ_)
open import Valued.Joins Variables using (sides-startᵛ; sides-finishᵛ)
open import Valued.Cubes Variables
open import Valued.Sides Variables

-- A value of a term that is equal to s
along : (A : Tyᵛ (yoᵛ Φ) i) (s : Tmᵛ (yoᵛ Φ) A) {u : Tm (cube Φ) ⌊ A ⌋ᵀ} → ⌊ s ⌋ᵗ ≡ u → Holdsᵛ A u
along A s e = carry₀ (λ u _ → Holdsᵛ A u) (atᵛ A s) e

along-shift : (A : Tyᵛ (yoᵛ Φ) i) (s : Tmᵛ (yoᵛ Φ) A) {u : Tm (cube Φ) ⌊ A ⌋ᵀ} (e : ⌊ s ⌋ᵗ ≡ u) (δ : Φ' ⇒ Φ) {s' : Tmᵛ (yoᵛ Φ') (A [ onᵛ δ ]ᵛᵀ)} → s [ onᵛ δ ]ᵛ refl ≡ω s' → (e' : ⌊ s' ⌋ᵗ ≡ u [ δ ] refl) →
  shiftᵛ A u (along A s e) δ ≡ along (A [ onᵛ δ ]ᵛᵀ) s' e'
along-shift A s refl δ refl e' = at-shift s δ

along-type : {A B : Tyᵛ (yoᵛ Φ) i} (D : B ≡ω A) (t : Tmᵛ (yoᵛ Φ) A) (s : Tmᵛ (yoᵛ Φ) B) → s ≡ω t [ idᵛ ]ᵛ D → {u : Tm (cube Φ) ⌊ B ⌋ᵀ} (e : ⌊ s ⌋ᵗ ≡ u)
  (E : about ⌊ A ⌋ᵀ (saysᵛ A) ≡ about ⌊ B ⌋ᵀ (saysᵛ B)) (e' : u ≡ ⌊ t ⌋ᵗ [ id ] sym (cong type E)) →
  carry₀ (λ v _ → Holdsᵛ B v) (along B s e) e' ≡ moved-to {X = about ⌊ A ⌋ᵀ (saysᵛ A)} {about ⌊ B ⌋ᵀ (saysᵛ B)} E ⌊ t ⌋ᵗ (atᵛ A t)
along-type refl t s refl refl E e' = refl

along-same : (A : Tyᵛ (yoᵛ Φ) i) (s t : Tmᵛ (yoᵛ Φ) A) → s ≡ω t → {u : Tm (cube Φ) ⌊ A ⌋ᵀ} (e : ⌊ s ⌋ᵗ ≡ u) (e' : u ≡ ⌊ t ⌋ᵗ) → carry₀ (λ v _ → Holdsᵛ A v) (along A s e) e' ≡ atᵛ A t
along-same A s t refl refl e' = refl

says-same : {A B : Tyᵛ (yoᵛ Φ) i} → A ≡ω B → about ⌊ A ⌋ᵀ (saysᵛ A) ≡ about ⌊ B ⌋ᵀ (saysᵛ B)
says-same refl = refl

-- What a type over a cube has to come with, so that its elements can be carried along lines and its sides composed.
-- Each operation gives terms with their values, and the terms are the ones that carrying and composing are equal to.
record Operations {Ψ : Cube} {i : Nat} (T : Tyᵛ (yoᵛ Ψ) i) : Setω where
  field
    built : ∀ Φ → Φ ⇒ Ψ → Form (cube Φ) i
    stays : ∀ Φ → (Φ +) ⇒ Ψ → Prop
    stays-shift : ∀ Φ ρ → stays Φ ρ → ∀ Φ' (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) → stays Φ' (ρ ∘ ((δ ∘ pI) ,I k))
    stays-const : ∀ Φ (ρ : Φ ⇒ Ψ) → stays Φ (ρ ∘ pI)
    stays-type : ∀ Φ ρ → stays Φ ρ → T [ onᵛ {yoᵛ (Φ +)} ρ ]ᵛᵀ ≡ω T [ onᵛ {yoᵛ (Φ +)} (ρ ∘ ⟨ start ⟩I ∘ pI) ]ᵛᵀ
  Reached : ∀ Φ → (Φ +) ⇒ Ψ → Int (cube Φ) → Prop
  Reached Φ ρ r = ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → stays Φ' (ρ ∘ (δ ↑I))
  field
    carriedᵒ : ∀ Φ ρ r → Reached Φ ρ r → Tmᵛ (yoᵛ Φ) (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) → Tmᵛ (yoᵛ Φ) (T [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ)
    carried-syn : ∀ Φ ρ r h t (c : Unchanging (⌊ T ⌋ᵀ [ ρ ]T) r) → ⌊ carriedᵒ Φ ρ r h t ⌋ᵗ ≡ transp (⌊ T ⌋ᵀ [ ρ ]T) r c ⌊ t ⌋ᵗ refl
    carried-shift : ∀ Φ ρ r h t Φ' (δ : Φ' ⇒ Φ) → carriedᵒ Φ ρ r h t [ onᵛ δ ]ᵛ refl ≡ω carriedᵒ Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) (λ Φ'' δ' f → h Φ'' (δ ∘ δ') f) (t [ onᵛ δ ]ᵛ refl)
    carried-reached : ∀ Φ ρ r h t (f : r ≡ finish) (e : T [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ ≡ω T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) → carriedᵒ Φ ρ r h t ≡ω t [ idᵛ ]ᵛ e
    joinedᵒ : ∀ Φ (ρ : Φ ⇒ Ψ) {r : Int (cube Φ)} {s : Int (cube Φ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (T [ onᵛ (ρ ∘ pI ∘ pF) ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Φ) (T [ onᵛ ρ ]ᵛᵀ)) →
      a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl → Tmᵛ (yoᵛ Φ) (T [ onᵛ ρ ]ᵛᵀ)
    joined-syn : ∀ Φ ρ {r s} c u a b (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joinedᵒ Φ ρ {r} {s} c u a b ⌋ᵗ ≡ comp {A = ⌊ T ⌋ᵀ [ ρ ]T} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
    joined-shift : ∀ Φ ρ {r s} c u a b Φ' (δ : Φ' ⇒ Φ) b' → joinedᵒ Φ ρ {r} {s} c u a b [ onᵛ δ ]ᵛ refl ≡ω
      joinedᵒ Φ' (ρ ∘ δ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (onᵛ δ ↑Iᵛ) ]ᵛ refl) (a [ onᵛ δ ]ᵛ refl) b'
    joined-reached : ∀ Φ ρ {r s} c u a b (f : r ≡ finish) → joinedᵒ Φ ρ {r} {s} c u a b ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
    completedᵒ : Variables → ∀ Φ (ρ : Φ ⇒ Ψ) (K : Regionᵛ (yoᵛ Φ)) → Tmᵛ (yoᵛ Φ ▷Rᵛ K) (T [ onᵛ ρ ]ᵛᵀ) → Tmᵛ (yoᵛ Φ) (T [ onᵛ ρ ]ᵛᵀ)
    completed-syn : ∀ v Φ ρ K u → ⌊ completedᵒ v Φ ρ K u ⌋ᵗ ≡ ⌊ u ⌋ᵗ
    completed-shift : ∀ v Φ ρ K u Φ' (δ : Φ' ⇒ Φ) → completedᵒ v Φ ρ K u [ onᵛ δ ]ᵛ refl ≡ω completedᵒ v Φ' (ρ ∘ δ) (K [ onᵛ δ ]ᴿ) (u [ _↑Rᵛ {K = K} (onᵛ δ) ]ᵛ refl)
    completed-reached : ∀ v Φ ρ K u (f : Everywhere K) → completedᵒ v Φ ρ K u ≡ω u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl
open Operations public

module _ {Ψ : Cube} {i : Nat} {T : Tyᵛ (yoᵛ Ψ) i} (O : Operations T) where

  unchanged-types : ∀ Φ ρ r → Reached O Φ ρ r → r ≡ finish → T [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ ≡ω T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ
  unchanged-types Φ ρ r h f = congω (λ (X : Tyᵛ (yoᵛ (Φ +)) i) → X [ onᵛ {yoᵛ Φ} {Φ +} ⟨ finish ⟩I ]ᵛᵀ) (stays-type O Φ ρ (h Φ id f))

  problem-of : ∀ Φ (ρ : Φ ⇒ Ψ) → Open (saysᵛ T ∥ ρ) → Tmᵛ (yoᵛ Φ) (T [ onᵛ ρ ]ᵛᵀ)
  problem-of Φ ρ B = joinedᵒ O Φ ρ {reached B} {along-sides B} (face-stays B) (sidesᵛ (T [ onᵛ ρ ]ᵛᵀ) (along-sides B) (sides-term B) (all-sides B) refl) (baseᵛ (T [ onᵛ ρ ]ᵛᵀ) (base-term B) (base B))
    (meetsᵛ (T [ onᵛ ρ ]ᵛᵀ) {reached B} (face-stays B) (all-sides B) (base B) (start-agrees B) (start-meets B))

  problem-syn : ∀ Φ (ρ : Φ ⇒ Ψ) (B : Open (saysᵛ T ∥ ρ)) → ⌊ problem-of Φ ρ B ⌋ᵗ ≡ composed B
  problem-syn Φ ρ B = joined-syn O Φ ρ {reached B} {along-sides B} (face-stays B) _ _ _ (start-agrees B)

  completion : Variables → ∀ Φ (ρ : Φ ⇒ Ψ) (t : Tm (cube Φ) (⌊ T ⌋ᵀ [ ρ ]T)) → Part (saysᵛ T ∥ ρ) t → Tmᵛ (yoᵛ Φ) (T [ onᵛ ρ ]ᵛᵀ)
  completion v Φ ρ t P = completedᵒ O v Φ ρ (regionᵛ (known-on P)) (partᵛ (T [ onᵛ ρ ]ᵛᵀ) t P refl)

  moves-from : Moves (saysᵛ T)
  form moves-from = built O
  still moves-from = stays O
  still-shift moves-from = stays-shift O
  still-const moves-from = stays-const O
  still-same moves-from Φ ρ h = says-same {A = T [ onᵛ ρ ]ᵛᵀ} {T [ onᵛ (ρ ∘ ⟨ start ⟩I ∘ pI) ]ᵛᵀ} (stays-type O Φ ρ h)
  move moves-from Φ ρ r c h t tᴹ = along (T [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ) (carriedᵒ O Φ ρ r h (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ)) (carried-syn O Φ ρ r h (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ) c)
  move-shift moves-from Φ ρ r c h t tᴹ Φ' δ = along-shift (T [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ) (carriedᵒ O Φ ρ r h (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ)) (carried-syn O Φ ρ r h (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ) c) δ (carried-shift O Φ ρ r h (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ) Φ' δ) _
  move-reached moves-from Φ ρ r c h t tᴹ f e E = along-type (unchanged-types Φ ρ r h f) (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ) (carriedᵒ O Φ ρ r h (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ)) (carried-reached O Φ ρ r h (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ) f (unchanged-types Φ ρ r h f)) (carried-syn O Φ ρ r h (tmᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t tᴹ) c) E _
  join moves-from Φ ρ B = along (T [ onᵛ ρ ]ᵛᵀ) (problem-of Φ ρ B) (problem-syn Φ ρ B)
  join-shift moves-from Φ ρ B Φ' δ = along-shift (T [ onᵛ ρ ]ᵛᵀ) (problem-of Φ ρ B) (problem-syn Φ ρ B) δ (shifted (sides-atᵛ δ) (base-atᵛ δ)) _
    where
    shifted : ∀ {u a} → sidesᵛ (T [ onᵛ ρ ]ᵛᵀ) (along-sides B) (sides-term B) (all-sides B) refl [ _↑Fᵛ {r = along-sides B} (onᵛ δ ↑Iᵛ) ]ᵛ refl ≡ω u → baseᵛ (T [ onᵛ ρ ]ᵛᵀ) (base-term B) (base B) [ onᵛ δ ]ᵛ refl ≡ω a → {b : _} →
      problem-of Φ ρ B [ onᵛ δ ]ᵛ refl ≡ω joinedᵒ O Φ' (ρ ∘ δ) {reached B [ δ ]I} {along-sides B [ δ ↑I ]I} (cong (_[ δ ↑I ]I) (face-stays B)) u a b
    shifted refl refl {b} = joined-shift O Φ ρ {reached B} {along-sides B} (face-stays B) _ _ _ Φ' δ b
  join-reached moves-from Φ ρ B f = trans (along-same (T [ onᵛ ρ ]ᵛᵀ) (problem-of Φ ρ B) _ (joined-reached O Φ ρ {reached B} {along-sides B} (face-stays B) _ _ _ f) (problem-syn Φ ρ B) _) (finish-at {A = T [ onᵛ ρ ]ᵛᵀ} (face-stays B) (all-sides B) f)
  complete moves-from v Φ ρ t P = along (T [ onᵛ ρ ]ᵛᵀ) (completion v Φ ρ t P) (completed-syn O v Φ ρ (regionᵛ (known-on P)) _)
  complete-shift moves-from v Φ ρ t P Φ' δ = along-shift (T [ onᵛ ρ ]ᵛᵀ) (completion v Φ ρ t P) (completed-syn O v Φ ρ (regionᵛ (known-on P)) _) δ (shifted (part-atᵛ {P = P} δ)) _
    where
    shifted : ∀ {u} → partᵛ (T [ onᵛ ρ ]ᵛᵀ) t P refl [ _↑Rᵛ {K = regionᵛ (known-on P)} (onᵛ δ) ]ᵛ refl ≡ω u → completion v Φ ρ t P [ onᵛ δ ]ᵛ refl ≡ω completedᵒ O v Φ' (ρ ∘ δ) (regionᵛ (known-on P ∣ʳ δ)) u
    shifted refl = completed-shift O v Φ ρ (regionᵛ (known-on P)) _ Φ' δ
  complete-reached moves-from v Φ ρ t P f = trans (along-same (T [ onᵛ ρ ]ᵛᵀ) (completion v Φ ρ t P) _ (completed-reached O v Φ ρ (regionᵛ (known-on P)) _ (everywhere {K = regionᵛ (known-on P)} f)) (completed-syn O v Φ ρ (regionᵛ (known-on P)) _) refl) (part-there {A = T [ onᵛ ρ ]ᵛᵀ} P f)

-- A type over a cube with operations, as a type whose elements move
moving-by : {Ψ : Cube} {i : Nat} {T : Tyᵛ (yoᵛ Ψ) i} → Operations T → Moving Ψ i
moving-by {T = T} O = moving (about ⌊ T ⌋ᵀ (saysᵛ T)) (moves-from O)

-- What is built in the same way from equal parts moves in the same way.
same-moving : {A : Setω} {Ψ : Cube} {i : Nat} {T : A → Tyᵛ (yoᵛ Ψ) i} (O : ∀ a → Operations (T a)) {a b : A} → a ≡ω b → moving-by (O a) ≡ moving-by (O b)
same-moving O refl = refl
