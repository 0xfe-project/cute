module Transport.Pairs where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Transport
open import Transport.Functions using (same-pair)

-- The parts of a pair. The type P stands for the type of pairs, so that it stays short.
module Parts {Γ : Con} {i : Nat} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} (pairs : P ≡ Σ A B) where

  front : ∀ {Δ} (σ : Sub Δ Γ) → Tm Δ (P [ σ ]T) → Tm Δ (A [ σ ]T)
  front σ t = part₁ {A = A [ σ ]T} {B [ σ ↑ ]T} t (cong (_[ σ ]T) pairs) refl

  back : ∀ {Δ} (σ : Sub Δ Γ) (t : Tm Δ (P [ σ ]T)) → Tm Δ (B [ σ , front σ t [ refl ] ]T)
  back σ t = part₂ {A = A [ σ ]T} {B [ σ ↑ ]T} t (cong (_[ σ ]T) pairs) refl

  both : ∀ {Δ} (σ : Sub Δ Γ) (a : Tm Δ (A [ σ ]T)) → Tm Δ (B [ σ , a [ refl ] ]T) → Tm Δ (P [ σ ]T)
  both σ a b = pair {A = A [ σ ]T} {B [ σ ↑ ]T} a b (cong (_[ σ ]T) pairs)

  same-both : ∀ {Δ} (σ : Sub Δ Γ) {a a' : Tm Δ (A [ σ ]T)} {b : Tm Δ (B [ σ , a [ refl ] ]T)} {b' : Tm Δ (B [ σ , a' [ refl ] ]T)} → a ≡ a' →
    (e : B [ σ , a [ refl ] ]T ≡ B [ σ , a' [ refl ] ]T) → b ≡ b' [ id ] e → both σ a b ≡ both σ a' b'
  same-both σ refl e refl = refl

  -- A pair is given by its parts.
  whole : ∀ {Δ} {Q D : Ty Δ i} {E : Ty (Δ ▷ D) i} (h : Q ≡ Σ D E) (t : Tm Δ Q) → pair {A = D} {E} (part₁ t h refl) (part₂ t h refl) h ≡ t
  whole refl t = pair-parts

-- The first part is carried to every place of the line, and then the second part is carried along with it.
module Pairs {Γ : Con} {i : Nat} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} (pairs : P ≡ Σ A B) (S : Transport A) (T : Transport B) where

  open Parts {A = A} {B} {P} pairs

  module Along {Δ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (h : Still σ r) where

    -- What a first part at the start is at the place k
    forth-line : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Sub (Θ ▷I) Γ
    forth-line δ k = σ ∘ ((δ ∘ pI) ,I (k [ pI ]I ∩ qI))

    forth-still : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Still (forth-line δ k) (r [ δ ]I ∪ opposite k)
    forth-still δ k = either (still-at h δ (k [ pI ]I ∩ qI)) (still-where {σ = σ} δ (k [ pI ]I ∩ qI) {start} {opposite k} (cong (λ k → opposite (k [ pI ]I) ∩ qI) on-face))

    forth : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Tm Θ (A [ σ ∘ (δ ,I start) ]T) → Tm Θ (A [ σ ∘ (δ ,I k) ]T)
    forth δ k v = transport S (forth-line δ k) (r [ δ ]I ∪ opposite k) (forth-still δ k) v

    forth[] : ∀ {Θ Ω} (δ : Sub Θ Δ) (k : Int Θ) (v : Tm Θ (A [ σ ∘ (δ ,I start) ]T)) (τ : Sub Ω Θ) →
      forth δ k v [ τ ] refl ≡ forth (δ ∘ τ) (k [ τ ]I) (v [ τ ] refl)
    forth[] δ k v τ = transport[] S (forth-line δ k) (r [ δ ]I ∪ opposite k) (forth-still δ k) v τ

    forth-from-start : ∀ {Θ} (δ : Sub Θ Δ) (v : Tm Θ (A [ σ ∘ (δ ,I start) ]T)) → forth δ start v ≡ v
    forth-from-start δ v = transport-reached S (forth-line δ start) finish (forth-still δ start) v refl refl refl

    forth-stays : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) (v : Tm Θ (A [ σ ∘ (δ ,I start) ]T)) → r [ δ ]I ≡ finish → Constant (σ ∘ (δ ↑I)) →
      (e : A [ σ ∘ (δ ,I k) ]T ≡ A [ σ ∘ (δ ,I start) ]T) → forth δ k v ≡ v [ id ] e
    forth-stays δ k v f c e = transport-reached S (forth-line δ k) (r [ δ ]I ∪ opposite k) (forth-still δ k) v (cong (_∪ opposite k) f)
      (constant-at c id (k [ pI ]I ∩ qI)) e

    module _ (a : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T)) where

      line : Sub (Δ ▷I) (Γ ▷ A)
      line = σ , forth pI qI (a [ pI ] refl) [ refl ]

      line-at : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → line ∘ (δ ,I k) ≡ (σ ∘ (δ ,I k)) , forth δ k (a [ δ ] refl) [ refl ]
      line-at δ k = same-pair refl refl (forth[] pI qI (a [ pI ] refl) (δ ,I k))

      line-constant : ∀ {Θ} (δ : Sub Θ Δ) → r [ δ ]I ≡ finish → Constant (σ ∘ (δ ↑I)) → Constant (line ∘ (δ ↑I))
      line-constant δ f c = trans (line-at (δ ∘ pI) qI) (trans (same-pair c same-type (trans (stays qI) (cong (λ v → v [ id ] same-type) (sym (stays start)))))
          (sym (line-at (δ ∘ pI) start)))
        where
        same-type : A [ σ ∘ ((δ ∘ pI) ,I qI) ]T ≡ A [ σ ∘ ((δ ∘ pI) ,I start) ]T
        same-type = cong (A [_]T) c
        stays : (k : Int (_ ▷I)) → forth (δ ∘ pI) k (a [ δ ∘ pI ] refl) ≡ a [ δ ∘ pI ] cong (A [_]T) (constant-places {σ = σ ∘ (δ ↑I)} c pI k start)
        stays k = forth-stays (δ ∘ pI) k (a [ δ ∘ pI ] refl) (cong (_[ pI ]I) f) (constant-at {σ = σ ∘ (δ ↑I)} c pI qI) (cong (A [_]T) (constant-places {σ = σ ∘ (δ ↑I)} c pI k start))

      line-still : Still line r
      line-still = parts h (λ δ f → f)
        where
        parts : {s : Int Δ} → Still σ s → (∀ {Θ} (δ : Sub Θ Δ) → s [ δ ]I ≡ finish → r [ δ ]I ≡ finish) → Still line s
        parts nowhere w = nowhere
        parts (on c) w = on (line-constant pF (w pF on-face) c)
        parts (either {s} {s'} h h') w = either (parts h λ δ f → w δ (cong (_∪ (s' [ δ ]I)) f)) (parts h' λ δ f → w δ (cong ((s [ δ ]I) ∪_) f))

      line-start : line ∘ ⟨ start ⟩I ≡ (σ ∘ ⟨ start ⟩I) , a [ refl ]
      line-start = trans (line-at id start) (same-pair refl refl (forth-from-start id a))

      line-finish : line ∘ ⟨ finish ⟩I ≡ (σ ∘ ⟨ finish ⟩I) , forth id finish a [ refl ]
      line-finish = line-at id finish

      second-carried : Tm Δ (B [ (σ ∘ ⟨ start ⟩I) , a [ refl ] ]T) → Tm Δ (B [ (σ ∘ ⟨ finish ⟩I) , forth id finish a [ refl ] ]T)
      second-carried b = transport T line r line-still (b [ id ] cong (B [_]T) line-start) [ id ] cong (B [_]T) (sym line-finish)

    carried : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T) → Tm Δ (P [ σ ∘ ⟨ finish ⟩I ]T)
    carried t = both (σ ∘ ⟨ finish ⟩I) (forth id finish (front (σ ∘ ⟨ start ⟩I) t)) (second-carried (front (σ ∘ ⟨ start ⟩I) t) (back (σ ∘ ⟨ start ⟩I) t))

  module _ {Δ Θ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (h : Still σ r) (δ : Sub Θ Δ) where
    private
      module H = Along σ r h
      module H' = Along (σ ∘ (δ ↑I)) (r [ δ ]I) (still-at h δ qI)

    line-moved : (a : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T)) → H.line a ∘ (δ ↑I) ≡ H'.line (a [ δ ] refl)
    line-moved a = H.line-at a (δ ∘ pI) qI

    second-moved : (a : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T)) (b : Tm Δ (B [ (σ ∘ ⟨ start ⟩I) , a [ refl ] ]T))
      (e : B [ (σ ∘ (δ ,I finish)) , H.forth id finish a [ δ ] refl [ refl ] ]T ≡ B [ (σ ∘ (δ ,I finish)) , H'.forth id finish (a [ δ ] refl) [ refl ] ]T) →
      H.second-carried a b [ δ ] refl ≡ H'.second-carried (a [ δ ] refl) (b [ δ ] refl) [ id ] e
    second-moved a b e = trans
      (cong (λ v → v [ id ] cong (λ τ → B [ τ ∘ δ ]T) (sym (H.line-finish a))) (transport[] T (H.line a) r (H.line-still a) (b [ id ] cong (B [_]T) (H.line-start a)) δ))
      (cong (λ v → v [ id ] cong (λ τ → B [ τ ∘ δ ]T) (sym (H.line-finish a))) (same-transport T {h = still-at (H.line-still a) δ qI} {H'.line-still (a [ δ ] refl)} (line-moved a) refl
        (cong (λ l → B [ l ∘ ⟨ start ⟩I ]T) (line-moved a)) refl (cong (λ l → B [ l ∘ ⟨ finish ⟩I ]T) (line-moved a))))

    moved : (t : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T)) → H.carried t [ δ ] refl ≡ H'.carried (t [ δ ] refl)
    moved t = same-both (σ ∘ (δ ,I finish)) (H.forth[] id finish a δ) same-type (second-moved a (back (σ ∘ ⟨ start ⟩I) t) same-type)
      where
      a = front (σ ∘ ⟨ start ⟩I) t
      same-type : B [ (σ ∘ (δ ,I finish)) , H.forth id finish a [ δ ] refl [ refl ] ]T ≡ B [ (σ ∘ (δ ,I finish)) , H'.forth id finish (a [ δ ] refl) [ refl ] ]T
      same-type = cong (λ v → B [ (σ ∘ (δ ,I finish)) , v [ refl ] ]T) (H.forth[] id finish a δ)

  -- Where the line is constant and the face is reached, both parts stay the same.
  module _ {Δ} (τ : Sub Δ Γ) (r : Int Δ) (h : Still (τ ∘ pI) r) (f : r ≡ finish) where
    private module H = Along (τ ∘ pI) r h

    second-stays : (a : Tm Δ (A [ τ ]T)) (b : Tm Δ (B [ τ , a [ refl ] ]T)) (e : B [ τ , H.forth id finish a [ refl ] ]T ≡ B [ τ , a [ refl ] ]T) →
      H.second-carried a b ≡ b [ id ] e
    second-stays a b e = cong (λ v → v [ id ] cong (B [_]T) (sym (H.line-finish a)))
      (transport-reached T (H.line a) r (H.line-still a) (b [ id ] cong (B [_]T) (H.line-start a)) f (H.line-constant a id f refl)
        (cong (λ l → B [ l ∘ ⟨ finish ⟩I ]T) (H.line-constant a id f refl)))

    carried-stays : (t : Tm Δ (P [ τ ]T)) → H.carried t ≡ t
    carried-stays t = trans (same-both τ first-stays (cong (λ v → B [ τ , v [ refl ] ]T) first-stays) (second-stays (front τ t) (back τ t) (cong (λ v → B [ τ , v [ refl ] ]T) first-stays)))
        (whole (cong (_[ τ ]T) pairs) t)
      where
      first-stays : H.forth id finish (front τ t) ≡ front τ t
      first-stays = H.forth-stays id finish (front τ t) f refl refl

  stays : ∀ {Δ} {σ : Sub (Δ ▷I) Γ} (τ : Sub Δ Γ) → σ ≡ τ ∘ pI → (r : Int Δ) (h : Still σ r) (t : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T)) → r ≡ finish →
    (e : P [ σ ∘ ⟨ finish ⟩I ]T ≡ P [ σ ∘ ⟨ start ⟩I ]T) → Along.carried σ r h t ≡ t [ id ] e
  stays τ refl r h t f e = carried-stays τ r h f t

pairs : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} → P ≡ Σ A B → Transport A → Transport B → Transport P
pairs {A = A} {B} {P} e S T = record { transport = Along.carried ; transport[] = λ σ r h t δ → moved σ r h δ t ; transport-reached = λ σ r h t f c e → stays (σ ∘ ⟨ start ⟩I) c r h t f e }
  where
  open Pairs {A = A} {B} {P} e S T
