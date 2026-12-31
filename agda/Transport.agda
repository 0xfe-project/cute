module Transport where

open import Equality
open import Syntax
open import Faces

-- A line of replacements that is the same at every place of the line
Constant : Sub (Δ ▷I) Γ → Prop
Constant σ = σ ≡ σ ∘ ⟨ start ⟩I ∘ pI

-- Where a line of replacements does not change. A face can consist of several parts, and the line is constant on each of them.
-- It need not be the same constant on all of them, so nothing is said about the whole face at once.
data Still {Γ Δ : Con} (σ : Sub (Δ ▷I) Γ) : Int Δ → Prop where
  nowhere : Still σ start
  on : {r : Int Δ} → Constant (σ ∘ (pF {r = r} ↑I)) → Still σ r
  either : {r s : Int Δ} → Still σ r → Still σ s → Still σ (r ∪ s)

-- A constant line stays constant when its place is replaced.
constant-at : {σ : Sub (Δ ▷I) Γ} → Constant σ → (δ : Sub Θ Δ) (k : Int (Θ ▷I)) → Constant (σ ∘ ((δ ∘ pI) ,I k))
constant-at c δ k = trans (cong (_∘ ((δ ∘ pI) ,I k)) c) (sym (cong (_∘ ((δ ∘ pI) ,I (k [ ⟨ start ⟩I ∘ pI ]I))) c))

constant-places : {σ : Sub (Δ ▷I) Γ} → Constant σ → (δ : Sub Θ Δ) (k l : Int Θ) → σ ∘ (δ ,I k) ≡ σ ∘ (δ ,I l)
constant-places c δ k l = trans (cong (_∘ (δ ,I k)) c) (sym (cong (_∘ (δ ,I l)) c))

-- After a replacement that reaches a part of the face, the line is constant.
on-part : {σ : Sub (Δ ▷I) Γ} {r : Int Δ} → Constant (σ ∘ (pF {r = r} ↑I)) → (δ : Sub Θ Δ) → r [ δ ]I ≡ finish → Constant (σ ∘ (δ ↑I))
on-part c δ f = constant-at c (δ ,F f) qI

still-at : {σ : Sub (Δ ▷I) Γ} {r : Int Δ} → Still σ r → (δ : Sub Θ Δ) (k : Int (Θ ▷I)) → Still (σ ∘ ((δ ∘ pI) ,I k)) (r [ δ ]I)
still-at nowhere δ k = nowhere
still-at (on c) δ k = on (constant-at c (δ ↑F) (k [ pF ↑I ]I))
still-at (either h h') δ k = either (still-at h δ k) (still-at h' δ k)

-- A line that ends where another place is at the finish does not change there.
still-where : {σ : Sub (Δ ▷I) Γ} (δ : Sub Θ Δ) (k : Int (Θ ▷I)) {l : Int Δ} {i : Int Θ} → k [ pF {r = i} ↑I ]I ≡ l [ δ ∘ pF ∘ pI ]I → Still (σ ∘ ((δ ∘ pI) ,I k)) i
still-where {σ = σ} δ k e = on (trans (cong (λ k → σ ∘ ((δ ∘ pF ∘ pI) ,I k)) e) (sym (cong (λ k → σ ∘ ((δ ∘ pF ∘ pI) ,I (k [ ⟨ start ⟩I ∘ pI ]I))) e)))

-- Terms are equal where the face is reached if they are equal wherever the line is constant.
by-parts : {σ : Sub (Δ ▷I) Γ} {r : Int Δ} → Still σ r → (δ : Sub Θ Δ) → r [ δ ]I ≡ finish → {C : Ty Θ i} (t u : Tm Θ C) →
  (∀ {Ξ} (τ : Sub Ξ Θ) → Constant (σ ∘ ((δ ∘ τ) ↑I)) → t [ τ ] refl ≡ u [ τ ] refl) → t ≡ u
by-parts nowhere δ f t u e = all-equal f t u
by-parts {σ = σ} (on c) δ f t u e = e id (on-part {σ = σ} c δ f)
by-parts (either {r} {s} h h') δ f t u e = on-both {r = r [ δ ]I} {s [ δ ]I} f t u
  (by-parts h (δ ∘ pF) on-face _ _ λ τ → e (pF ∘ τ)) (by-parts h' (δ ∘ pF) on-face _ _ λ τ → e (pF ∘ τ))

-- What it means that elements of a type can be carried along every line of its variables.
-- The face r is where the line is constant, and the element stays the same there.
record Transport {Γ : Con} {i : Nat} (A : Ty Γ i) : Set where
  field
    transport : ∀ {Δ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) → Still σ r → Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T) → Tm Δ (A [ σ ∘ ⟨ finish ⟩I ]T)
    transport[] : ∀ {Δ Θ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (h : Still σ r) (t : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T)) (δ : Sub Θ Δ) →
      transport σ r h t [ δ ] refl ≡ transport (σ ∘ (δ ↑I)) (r [ δ ]I) (still-at h δ qI) (t [ δ ] refl)
    transport-reached : ∀ {Δ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (h : Still σ r) (t : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T)) → r ≡ finish → Constant σ →
      (e : A [ σ ∘ ⟨ finish ⟩I ]T ≡ A [ σ ∘ ⟨ start ⟩I ]T) → transport σ r h t ≡ t [ id ] e
open Transport public

-- For a face that is a single part, the element stays the same wherever the face is reached.
transport-on : {A : Ty Γ i} (T : Transport A) (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (c : Constant (σ ∘ (pF {r = r} ↑I))) (t : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T))
  (δ : Sub Θ Δ) → r [ δ ]I ≡ finish → (e : A [ σ ∘ (δ ,I finish) ]T ≡ A [ σ ∘ (δ ,I start) ]T) → transport T σ r (on c) t [ δ ] refl ≡ t [ δ ] e
transport-on T σ r c t δ f e = trans (transport[] T σ r (on c) t δ)
  (transport-reached T (σ ∘ (δ ↑I)) (r [ δ ]I) (still-at {σ = σ} (on c) δ qI) (t [ δ ] refl) f (on-part {σ = σ} c δ f) e)

same-transport : {A : Ty Γ i} (T : Transport A) {σ σ' : Sub (Δ ▷I) Γ} {r r' : Int Δ} {h : Still σ r} {h' : Still σ' r'}
  {t : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T)} {t' : Tm Δ (A [ σ' ∘ ⟨ start ⟩I ]T)} → σ ≡ σ' → r ≡ r' → (e : A [ σ ∘ ⟨ start ⟩I ]T ≡ A [ σ' ∘ ⟨ start ⟩I ]T) → t ≡ t' [ id ] e →
  (d : A [ σ ∘ ⟨ finish ⟩I ]T ≡ A [ σ' ∘ ⟨ finish ⟩I ]T) → transport T σ r h t ≡ transport T σ' r' h' t' [ id ] d
same-transport T refl refl e refl d = refl

-- The types of numbers, the unit type, the empty type and the universes do not depend on variables, so every line of them is constant and nothing happens.
numbers : Transport (ℕ {Γ})
numbers = record { transport = λ σ r h t → t ; transport[] = λ σ r h t δ → refl ; transport-reached = λ σ r h t f c e → refl }

units : Transport (Unit {Γ})
units = record { transport = λ σ r h t → t ; transport[] = λ σ r h t δ → refl ; transport-reached = λ σ r h t f c e → refl }

empties : Transport (Empty {Γ})
empties = record { transport = λ σ r h t → t ; transport[] = λ σ r h t δ → refl ; transport-reached = λ σ r h t f c e → refl }

universes : Transport (U {Γ} i)
universes = record { transport = λ σ r h t → t ; transport[] = λ σ r h t δ → refl ; transport-reached = λ σ r h t f c e → refl }

raised : {A : Ty Γ i} → Transport A → Transport (Up A)
raised {A = A} T = record
  { transport = λ σ r h t → raise {A = A [ σ ∘ ⟨ finish ⟩I ]T} (transport T σ r h (lower {A = A [ σ ∘ ⟨ start ⟩I ]T} t refl refl)) refl
  ; transport[] = λ σ r h t δ → cong (λ v → raise {A = A [ σ ∘ (δ ,I finish) ]T} v refl) (transport[] T σ r h (lower {A = A [ σ ∘ ⟨ start ⟩I ]T} t refl refl) δ)
  ; transport-reached = λ σ r h t f c e → trans
      (cong (λ v → raise {A = A [ σ ∘ ⟨ finish ⟩I ]T} v refl)
        (transport-reached T σ r h (lower {A = A [ σ ∘ ⟨ start ⟩I ]T} t refl refl) f c (cong (A [_]T) (constant-places c id finish start))))
      refl }
