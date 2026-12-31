module Transport.Functions where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Pairs
open import Transport

same-pair : {A : Ty Γ i} {σ σ' : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)} {t' : Tm Δ (A [ σ' ]T)} → σ ≡ σ' → (e : A [ σ ]T ≡ A [ σ' ]T) → t ≡ t' [ id ] e →
  _,_[_] {A = A} σ t refl ≡ σ' , t' [ refl ]
same-pair refl e refl = refl

-- An argument at the finish is carried back to the start, and then the result of the function is carried to the finish.
-- The type P stands for the type of functions, so that it stays short.
module Functions {Γ : Con} {i : Nat} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} (function : P ≡ Π A B) (S : Transport A) (T : Transport B) where

  at : ∀ {Δ} (σ : Sub Δ Γ) → Tm Δ (P [ σ ]T) → (v : Tm Δ (A [ σ ]T)) → Tm Δ (B [ σ , v [ refl ] ]T)
  at σ t v = app {A = A [ σ ]T} {B [ σ ↑ ]T} t (cong (_[ σ ]T) function) v refl

  module Along {Δ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (h : Still σ r) where

    -- What an argument at the finish is at the place k
    back-line : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Sub (Θ ▷I) Γ
    back-line δ k = σ ∘ ((δ ∘ pI) ,I (k [ pI ]I ∪ opposite qI))

    back-still : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Still (back-line δ k) (r [ δ ]I ∪ k)
    back-still δ k = either (still-at h δ (k [ pI ]I ∪ opposite qI)) (still-where {σ = σ} δ (k [ pI ]I ∪ opposite qI) {finish} {k} (cong (λ k → k [ pI ]I ∪ opposite qI) on-face))

    back : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Tm Θ (A [ σ ∘ (δ ,I finish) ]T) → Tm Θ (A [ σ ∘ (δ ,I k) ]T)
    back δ k v = transport S (back-line δ k) (r [ δ ]I ∪ k) (back-still δ k) v

    back[] : ∀ {Θ Ω} (δ : Sub Θ Δ) (k : Int Θ) (v : Tm Θ (A [ σ ∘ (δ ,I finish) ]T)) (τ : Sub Ω Θ) →
      back δ k v [ τ ] refl ≡ back (δ ∘ τ) (k [ τ ]I) (v [ τ ] refl)
    back[] δ k v τ = transport[] S (back-line δ k) (r [ δ ]I ∪ k) (back-still δ k) v τ

    back-from-finish : ∀ {Θ} (δ : Sub Θ Δ) (v : Tm Θ (A [ σ ∘ (δ ,I finish) ]T)) → back δ finish v ≡ v
    back-from-finish δ v = transport-reached S (back-line δ finish) finish (back-still δ finish) v refl refl refl

    back-stays : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) (v : Tm Θ (A [ σ ∘ (δ ,I finish) ]T)) → r [ δ ]I ≡ finish → Constant (σ ∘ (δ ↑I)) →
      (e : A [ σ ∘ (δ ,I k) ]T ≡ A [ σ ∘ (δ ,I finish) ]T) → back δ k v ≡ v [ id ] e
    back-stays δ k v f c e = transport-reached S (back-line δ k) (r [ δ ]I ∪ k) (back-still δ k) v (cong (_∪ k) f)
      (constant-at c id (k [ pI ]I ∪ opposite qI)) e

    argument : Tm (Δ ▷ A [ σ ∘ ⟨ finish ⟩I ]T ▷I) (A [ σ ∘ (p ↑I) ]T)
    argument = back (p ∘ pI) qI (q refl [ pI ] refl)

    argument-at : ∀ {Θ} (δ : Sub Θ (Δ ▷ A [ σ ∘ ⟨ finish ⟩I ]T)) (k : Int Θ) → argument [ δ ,I k ] refl ≡ back (p ∘ δ) k (q refl [ δ ] refl)
    argument-at δ k = back[] (p ∘ pI) qI (q refl [ pI ] refl) (δ ,I k)

    -- The line of the variables together with the argument
    line : Sub (Δ ▷ A [ σ ∘ ⟨ finish ⟩I ]T ▷I) (Γ ▷ A)
    line = (σ ∘ (p ↑I)) , argument [ refl ]

    line-at : ∀ {Θ} (δ : Sub Θ (Δ ▷ A [ σ ∘ ⟨ finish ⟩I ]T)) (k : Int Θ) → line ∘ (δ ,I k) ≡ (σ ∘ ((p ∘ δ) ,I k)) , back (p ∘ δ) k (q refl [ δ ] refl) [ refl ]
    line-at δ k = same-pair refl refl (argument-at δ k)

    line-constant : ∀ {Θ} (δ : Sub Θ (Δ ▷ A [ σ ∘ ⟨ finish ⟩I ]T)) → r [ p ∘ δ ]I ≡ finish → Constant (σ ∘ ((p ∘ δ) ↑I)) → Constant (line ∘ (δ ↑I))
    line-constant δ f c = trans (line-at (δ ∘ pI) qI) (trans (same-pair c same-type (trans (stays qI) (cong (λ v → v [ id ] same-type) (sym (stays start)))))
        (sym (line-at (δ ∘ pI) start)))
      where
      same-type : A [ σ ∘ ((p ∘ δ ∘ pI) ,I qI) ]T ≡ A [ σ ∘ ((p ∘ δ ∘ pI) ,I start) ]T
      same-type = cong (A [_]T) c
      stays : (k : Int (_ ▷I)) → back (p ∘ δ ∘ pI) k (q refl [ δ ∘ pI ] refl) ≡ q refl [ δ ∘ pI ] cong (A [_]T) (constant-places {σ = σ ∘ ((p ∘ δ) ↑I)} c pI k finish)
      stays k = back-stays (p ∘ δ ∘ pI) k (q refl [ δ ∘ pI ] refl) (cong (_[ pI ]I) f) (constant-at {σ = σ ∘ ((p ∘ δ) ↑I)} c pI qI)
        (cong (A [_]T) (constant-places {σ = σ ∘ ((p ∘ δ) ↑I)} c pI k finish))

    line-still : Still line (r [ p ]I)
    line-still = parts h (λ δ f → f)
      where
      parts : {s : Int Δ} → Still σ s → (∀ {Θ} (δ : Sub Θ Δ) → s [ δ ]I ≡ finish → r [ δ ]I ≡ finish) → Still line (s [ p ]I)
      parts nowhere w = nowhere
      parts (on c) w = on (line-constant pF (w (p ∘ pF) on-face) (on-part {σ = σ} c (p ∘ pF) on-face))
      parts (either {s} {s'} h h') w = either (parts h λ δ f → w δ (cong (_∪ (s' [ δ ]I)) f)) (parts h' λ δ f → w δ (cong ((s [ δ ]I) ∪_) f))

    line-ends : line ∘ ⟨ finish ⟩I ≡ (σ ∘ ⟨ finish ⟩I) ↑
    line-ends = trans (line-at id finish) (same-pair refl refl (back-from-finish p (q refl)))

    -- The function at the argument that was carried back
    module _ (t : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T)) where
      from : Tm (Δ ▷ A [ σ ∘ ⟨ finish ⟩I ]T) (B [ line ∘ ⟨ start ⟩I ]T)
      from = at (σ ∘ ⟨ start ⟩I ∘ p) (t [ p ] refl) (argument [ ⟨ start ⟩I ] refl)

      to : Tm (Δ ▷ A [ σ ∘ ⟨ finish ⟩I ]T) (B [ (σ ∘ ⟨ finish ⟩I) ↑ ]T)
      to = transport T line (r [ p ]I) line-still from [ id ] cong (B [_]T) (sym line-ends)

      carried : Tm Δ (P [ σ ∘ ⟨ finish ⟩I ]T)
      carried = lam {A = A [ σ ∘ ⟨ finish ⟩I ]T} {B [ (σ ∘ ⟨ finish ⟩I) ↑ ]T} to (cong (_[ σ ∘ ⟨ finish ⟩I ]T) function)

  same-to : ∀ {Δ} {σ : Sub Δ Γ} {t t' : Tm (Δ ▷ A [ σ ]T) (B [ σ ↑ ]T)} → t ≡ t' →
    lam {A = A [ σ ]T} {B [ σ ↑ ]T} t (cong (_[ σ ]T) function) ≡ lam {A = A [ σ ]T} {B [ σ ↑ ]T} t' (cong (_[ σ ]T) function)
  same-to refl = refl

  same-at : ∀ {Δ} (σ : Sub Δ Γ) (t : Tm Δ (P [ σ ]T)) {v w : Tm Δ (A [ σ ]T)} (e : B [ σ , v [ refl ] ]T ≡ B [ σ , w [ refl ] ]T) → v ≡ w → at σ t v ≡ at σ t w [ id ] e
  same-at σ t e refl = refl

  -- A function is given by what it is at every argument.
  whole : ∀ {Δ} {Q D : Ty Δ i} {E : Ty (Δ ▷ D) i} (h : Q ≡ Π D E) (t : Tm Δ Q) →
    lam {A = D} {E} (app {A = D [ p ]T} {E [ p ↑ ]T} (t [ p ] refl) (cong (_[ p ]T) h) (q refl) refl) h ≡ t
  whole refl t = Πη

  module _ {Δ Θ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (h : Still σ r) (t : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T)) (δ : Sub Θ Δ) where
    private
      module H = Along σ r h
      module H' = Along (σ ∘ (δ ↑I)) (r [ δ ]I) (still-at h δ qI)

    up : Sub (Θ ▷ A [ σ ∘ (δ ,I finish) ]T) (Δ ▷ A [ σ ∘ ⟨ finish ⟩I ]T)
    up = δ ↑

    line-moved : H.line ∘ (up ↑I) ≡ H'.line
    line-moved = H.line-at (up ∘ pI) qI

    argument-moved : H.argument [ ⟨ start ⟩I ∘ up ] refl ≡ H'.argument [ ⟨ start ⟩I ] refl
    argument-moved = trans (H.argument-at up start) (sym (H'.argument-at id start))

    from-moved : H.from t [ up ] refl ≡ H'.from (t [ δ ] refl) [ id ] cong (λ l → B [ l ∘ ⟨ start ⟩I ]T) line-moved
    from-moved = same-at (σ ∘ (δ ↑I) ∘ ⟨ start ⟩I ∘ p) (t [ δ ∘ p ] refl) (cong (λ l → B [ l ∘ ⟨ start ⟩I ]T) line-moved) argument-moved

    to-moved : H.to t [ up ] refl ≡ H'.to (t [ δ ] refl)
    to-moved = trans
      (cong (λ v → v [ id ] cong (λ τ → B [ τ ∘ up ]T) (sym H.line-ends)) (transport[] T H.line (r [ p ]I) H.line-still (H.from t) up))
      (cong (λ v → v [ id ] cong (λ τ → B [ τ ∘ up ]T) (sym H.line-ends)) (same-transport T {h = still-at H.line-still up qI} {H'.line-still} line-moved refl
        (cong (λ l → B [ l ∘ ⟨ start ⟩I ]T) line-moved) from-moved (cong (λ l → B [ l ∘ ⟨ finish ⟩I ]T) line-moved)))

    moved : H.carried t [ δ ] refl ≡ H'.carried (t [ δ ] refl)
    moved = same-to {σ = σ ∘ (δ ,I finish)} to-moved

  -- Where the line is constant and the face is reached, the function stays the same.
  module _ {Δ} (τ : Sub Δ Γ) (r : Int Δ) (h : Still (τ ∘ pI) r) (t : Tm Δ (P [ τ ]T)) (f : r ≡ finish) where
    private module H = Along (τ ∘ pI) r h

    argument-stays : H.argument [ ⟨ start ⟩I ] refl ≡ q refl
    argument-stays = trans (H.argument-at id start) (H.back-stays p start (q refl) (cong (_[ p ]I) f) refl refl)

    line-start : H.line ∘ ⟨ start ⟩I ≡ τ ↑
    line-start = same-pair refl refl argument-stays

    from-stays : H.from t ≡ at (τ ∘ p) (t [ p ] refl) (q refl) [ id ] cong (B [_]T) line-start
    from-stays = same-at (τ ∘ p) (t [ p ] refl) (cong (B [_]T) line-start) argument-stays

    to-stays : H.to t ≡ at (τ ∘ p) (t [ p ] refl) (q refl)
    to-stays = trans (cong (λ v → v [ id ] cong (B [_]T) (sym H.line-ends))
        (transport-reached T H.line (r [ p ]I) H.line-still (H.from t) (cong (_[ p ]I) f) (H.line-constant id (cong (_[ p ]I) f) refl)
          (cong (B [_]T) (trans H.line-ends (sym line-start)))))
      (cong (λ v → v [ id ] cong (B [_]T) (sym line-start)) from-stays)

    carried-stays : H.carried t ≡ t
    carried-stays = trans (same-to {σ = τ} to-stays) (whole (cong (_[ τ ]T) function) t)

  stays : ∀ {Δ} {σ : Sub (Δ ▷I) Γ} (τ : Sub Δ Γ) → σ ≡ τ ∘ pI → (r : Int Δ) (h : Still σ r) (t : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T)) → r ≡ finish →
    (e : P [ σ ∘ ⟨ finish ⟩I ]T ≡ P [ σ ∘ ⟨ start ⟩I ]T) → Along.carried σ r h t ≡ t [ id ] e
  stays τ refl r h t f e = carried-stays τ r h t f

functions : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} → P ≡ Π A B → Transport A → Transport B → Transport P
functions {A = A} {B} {P} function S T = record { transport = Along.carried ; transport[] = moved ; transport-reached = λ σ r h t f c e → stays (σ ∘ ⟨ start ⟩I) c r h t f e }
  where
  open Functions {A = A} {B} {P} function S T
