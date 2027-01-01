module Covered where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.Faces
open import Cubes.Cube

infixr 3 _,_

private variable
  r s : Int Γ
  Φ Ψ Ω : Cube

∩-swap : (r s : Int Γ) → r ∩ s ≡ s ∩ r
∩-swap r s = cong opposite (∪-swap (opposite r) (opposite s))

∩-regroup : (r s t : Int Γ) → (r ∩ s) ∩ t ≡ r ∩ (s ∩ t)
∩-regroup r s t = cong opposite (∪-regroup (opposite r) (opposite s) (opposite t))

∪-over-∩ : (r s t : Int Γ) → (r ∪ s) ∩ t ≡ (r ∩ t) ∪ (s ∩ t)
∪-over-∩ r s t = trans (∩-swap (r ∪ s) t) (trans (∩-over-∪ t r s)
  (trans (cong (_∪ (t ∩ s)) (∩-swap t r)) (cong ((r ∩ t) ∪_) (∩-swap t s))))

both : r ≡ finish → s ≡ finish → r ∩ s ≡ finish
both {s = s} f g = trans (cong (_∩ s) f) g

left : r ∩ s ≡ finish → r ≡ finish
left {r = r} {s} f = trans (sym (∪-absorbs r s)) (cong (r ∪_) f)

right : r ∩ s ≡ finish → s ≡ finish
right {r = r} {s} f = left {r = s} {r} (trans (∩-swap s r) f)

data Two (P Q : Prop) : Prop where
  _,_ : P → Q → Two P Q

two-first : {P Q : Prop} → Two P Q → P
two-first (a , b) = a

two-second : {P Q : Prop} → Two P Q → Q
two-second (a , b) = b

-- Places of a cube that are its variables or its ends
data Plain : (Ψ : Cube) → Int (cube Ψ) → Prop where
  plain-start  : Plain Ψ start
  plain-finish : Plain Ψ finish
  newest-place : Plain (Ψ +) qI
  older-place  : {r : Int (cube Ψ)} → Plain Ψ r → Plain (Ψ +) (r [ pI ]I)

-- Replacements that put plain places everywhere
data Simple (Φ : Cube) : (Ψ : Cube) → Φ ⇒ Ψ → Prop where
  nothing : {γ : Φ ⇒ ∙} → Simple Φ ∙ γ
  _,_ : {γ : Φ ⇒ Ψ +} → Simple Φ Ψ (pI ∘ γ) → Plain Φ (qI [ γ ]I) → Simple Φ (Ψ +) γ

plain-replaced : {r : Int (cube Ψ)} {γ : Φ ⇒ Ψ} → Plain Ψ r → Simple Φ Ψ γ → Plain Φ (r [ γ ]I)
plain-replaced plain-start g = plain-start
plain-replaced plain-finish g = plain-finish
plain-replaced newest-place (g , l) = l
plain-replaced (older-place k) (g , l) = plain-replaced k g

simple-∘ : {γ : Φ ⇒ Ψ} {δ : Ω ⇒ Φ} → Simple Φ Ψ γ → Simple Ω Φ δ → Simple Ω Ψ (γ ∘ δ)
simple-∘ nothing d = nothing
simple-∘ (g , l) d = simple-∘ g d , plain-replaced l d

simple-older : {γ : Φ ⇒ Ψ} → Simple Φ Ψ γ → Simple (Φ +) Ψ (γ ∘ pI)
simple-older nothing = nothing
simple-older (g , l) = simple-older g , older-place l

simple-id : ∀ Ψ → Simple Ψ Ψ id
simple-id ∙ = nothing
simple-id (Ψ +) = simple-older (simple-id Ψ) , newest-place

-- A place of a cube where both r and s are at the finish, over a replacement that reaches r
reaching : {r s : Int (cube Ψ)} (γ : Φ ⇒ Ψ) → r [ γ ]I ≡ finish → Sub (cube Φ ▷F s [ γ ]I) (cube Ψ ▷F r ∩ s)
reaching {r = r} {s} γ f = (γ ∘ pF) ,F both {r = r [ γ ∘ pF ]I} {s [ γ ∘ pF ]I} (cong (_[ pF ]I) f) on-face

-- Terms on r, and wherever else, are equal if they are equal after every simple replacement that reaches r.
Decides : (Ψ : Cube) → Int (cube Ψ) → Prop
Decides Ψ r = (s : Int (cube Ψ)) {j : Nat} {A : Ty (cube Ψ ▷F r ∩ s) j} (t u : Tm (cube Ψ ▷F r ∩ s) A) →
  (∀ Φ (γ : Φ ⇒ Ψ) → Simple Φ Ψ γ → (f : r [ γ ]I ≡ finish) → t [ reaching {r = r} {s} γ f ] refl ≡ u [ reaching {r = r} {s} γ f ] refl) → t ≡ u

-- If a replacement puts everything where the face is, it is enough to look there.
decides-by : {r : Int (cube Ψ)} (γ : Ψ ⇒ Ψ) → Simple Ψ Ψ γ → r [ γ ]I ≡ finish →
  (∀ {Δ} (σ : Sub Δ (cube Ψ)) → r [ σ ]I ≡ finish → γ ∘ σ ≡ σ) → Decides Ψ r
decides-by {Ψ} {r} γ g f back s {A = A} t u h = trans (sym (there t)) (trans (cong (λ v → v [ to-there ] sym (cong (A [_]T) goes)) (h Ψ γ g f)) (there u))
  where
  first : r [ pF {r = r ∩ s} ]I ≡ finish
  first = left {r = r [ pF ]I} {s [ pF ]I} on-face
  goes-back : γ ∘ pF {r = r ∩ s} ≡ pF
  goes-back = back pF first
  to-there : Sub (cube Ψ ▷F r ∩ s) (cube Ψ ▷F s [ γ ]I)
  to-there = pF ,F trans (cong (s [_]I) goes-back) (right {r = r [ pF ]I} {s [ pF ]I} on-face)
  same : {σ δ : Sub (cube Ψ ▷F r ∩ s) (cube Ψ)} (e : σ ≡ δ) (a : (r ∩ s) [ σ ]I ≡ finish) (b : (r ∩ s) [ δ ]I ≡ finish) →
    _≡_ {A = Sub (cube Ψ ▷F r ∩ s) (cube Ψ ▷F r ∩ s)} (σ ,F a) (δ ,F b)
  same refl a b = refl
  goes : reaching {r = r} {s} γ f ∘ to-there ≡ id
  goes = same goes-back (cong (_[ to-there ]I) (on-reaching)) on-face
    where
    on-reaching : (r ∩ s) [ γ ∘ pF {r = s [ γ ]I} ]I ≡ finish
    on-reaching = both {r = r [ γ ∘ pF ]I} {s [ γ ∘ pF ]I} (cong (_[ pF ]I) f) on-face
  there : (v : Tm (cube Ψ ▷F r ∩ s) A) → v [ reaching {r = r} {s} γ f ∘ to-there ] sym (cong (A [_]T) goes) ≡ v
  there v = kept goes (sym (cong (A [_]T) goes))
    where
    kept : ∀ {σ} → σ ≡ id → (e : A ≡ A [ σ ]T) → v [ σ ] e ≡ v
    kept refl e = refl

-- A replacement that puts a place at an end, and changes nothing where the place is already there
data Put (Ψ : Cube) (r : Int (cube Ψ)) (end : ∀ {Γ} → Int Γ) : Prop where
  put : (γ : Ψ ⇒ Ψ) → Simple Ψ Ψ γ → r [ γ ]I ≡ end → (∀ {Δ} (σ : Sub Δ (cube Ψ)) → r [ σ ]I ≡ end → γ ∘ σ ≡ σ) → Put Ψ r end

put-newest : {end : ∀ {Γ} → Int Γ} → (∀ {Γ Δ} (σ : Sub Δ Γ) → end [ σ ]I ≡ end) → Plain (Ψ +) end → Put (Ψ +) qI end
put-newest {Ψ} {end} kept l = put (pI ,I end) (simple-older (simple-id Ψ) , l) refl
  λ σ e → trans (cong ((pI ∘ σ) ,I_) (kept σ)) (cong ((pI ∘ σ) ,I_) (sym e))

put-older : {r : Int (cube Ψ)} {end : ∀ {Γ} → Int Γ} → (∀ {Γ Δ} (σ : Sub Δ Γ) → end [ σ ]I ≡ end) → Put Ψ r end → Put (Ψ +) (r [ pI ]I) end
put-older kept (put γ g f back) = put (γ ↑I) (simple-older g , newest-place) (trans (cong (_[ pI ]I) f) (kept pI))
  λ σ e → cong (_,I (qI [ σ ]I)) (back (pI ∘ σ) e)

data Kind (Ψ : Cube) (r : Int (cube Ψ)) : Prop where
  at-the-start : r ≡ start → Kind Ψ r
  at-the-finish : r ≡ finish → Kind Ψ r
  between : Put Ψ r start → Put Ψ r finish → Kind Ψ r

kind : {r : Int (cube Ψ)} → Plain Ψ r → Kind Ψ r
kind plain-start = at-the-start refl
kind plain-finish = at-the-finish refl
kind newest-place = between (put-newest (λ _ → refl) plain-start) (put-newest (λ _ → refl) plain-finish)
kind (older-place l) = older (kind l)
  where
  older : {r : Int (cube Ψ)} → Kind Ψ r → Kind (Ψ +) (r [ pI ]I)
  older (at-the-start e) = at-the-start (cong (_[ pI ]I) e)
  older (at-the-finish e) = at-the-finish (cong (_[ pI ]I) e)
  older (between a b) = between (put-older (λ _ → refl) a) (put-older (λ _ → refl) b)

decides-finish : {r : Int (cube Ψ)} → r ≡ finish → Decides Ψ r
decides-finish {Ψ} {r} e = decides-by {r = r} id (simple-id Ψ) e (λ _ _ → refl)

decides-start : {r : Int (cube Ψ)} → r ≡ start → Decides Ψ r
decides-start {r = r} e s t u h = all-equal never t u
  where
  never : start ≡ finish
  never = trans (sym (cong (_[ pF ]I) e)) (left {r = r [ pF ]I} {s [ pF ]I} on-face)

decides-put : {r : Int (cube Ψ)} → Put Ψ r finish → Decides Ψ r
decides-put {r = r} (put γ g f back) = decides-by {r = r} γ g f back

decides-opposite : {r : Int (cube Ψ)} → Put Ψ r start → Decides Ψ (opposite r)
decides-opposite {r = r} (put γ g f back) = decides-by {r = opposite r} γ g (cong opposite f) λ σ e → back σ (cong opposite e)

decides-∪ : {r r' : Int (cube Ψ)} → Decides Ψ r → Decides Ψ r' → Decides Ψ (r ∪ r')
decides-∪ {Ψ} {r} {r'} d d' s t u h = on-both {r = (r ∩ s) [ pF ]I} {(r' ∩ s) [ pF ]I} (trans (sym (cong (_[ pF ]I) (∪-over-∩ r r' s))) on-face) t u
    (on {r} (λ {γ = γ} e → cong (_∪ (r' [ γ ]I)) e) d) (on {r'} (λ {γ = γ} e → cong ((r [ γ ]I) ∪_) e) d')
  where
  on : {x : Int (cube Ψ)} → (∀ {Δ} {γ : Sub Δ (cube Ψ)} → x [ γ ]I ≡ finish → (r ∪ r') [ γ ]I ≡ finish) → Decides Ψ x →
    t [ pF {r = (x ∩ s) [ pF ]I} ] refl ≡ u [ pF ] refl
  on {x} wider d = cong (λ v → v [ from-both ] refl) (d s (t [ narrow ] refl) (u [ narrow ] refl) λ Φ γ g f → h Φ γ g (wider f))
    where
    narrow : Sub (cube Ψ ▷F x ∩ s) (cube Ψ ▷F (r ∪ r') ∩ s)
    narrow = pF ,F both {r = (r ∪ r') [ pF ]I} {s [ pF ]I} (wider (left {r = x [ pF ]I} {s [ pF ]I} on-face)) (right {r = x [ pF ]I} {s [ pF ]I} on-face)
    from-both : Sub (cube Ψ ▷F (r ∪ r') ∩ s ▷F (x ∩ s) [ pF ]I) (cube Ψ ▷F x ∩ s)
    from-both = second

-- Numbers on both faces are compared after replacements that reach the first, and then after those that reach the second.
decides-∩ : {r r' : Int (cube Ψ)} → Decides Ψ r → (∀ Φ (γ : Φ ⇒ Ψ) → Simple Φ Ψ γ → Decides Φ (r' [ γ ]I)) → Decides Ψ (r ∩ r')
decides-∩ {Ψ} {r} {r'} d d' s {A = A} t u h = trans (sym (there t)) (trans (cong (λ v → v [ regroup ] refl) (d (r' ∩ s) (t [ back ] refl) (u [ back ] refl) inner)) (there u))
  where
  back : Sub (cube Ψ ▷F r ∩ (r' ∩ s)) (cube Ψ ▷F r ∩ r' ∩ s)
  back = pF ,F trans (cong (_[ pF ]I) (∩-regroup r r' s)) on-face
  regroup : Sub (cube Ψ ▷F r ∩ r' ∩ s) (cube Ψ ▷F r ∩ (r' ∩ s))
  regroup = pF ,F trans (sym (cong (_[ pF ]I) (∩-regroup r r' s))) on-face
  there : (v : Tm (cube Ψ ▷F r ∩ r' ∩ s) A) → v [ back ∘ regroup ] refl ≡ v
  there v = refl
  inner : ∀ Φ (γ : Φ ⇒ Ψ) → Simple Φ Ψ γ → (f : r [ γ ]I ≡ finish) →
    t [ back ∘ reaching {r = r} {r' ∩ s} γ f ] refl ≡ u [ back ∘ reaching {r = r} {r' ∩ s} γ f ] refl
  inner Φ γ g f = d' Φ γ g (s [ γ ]I) (t [ back ∘ reaching {r = r} {r' ∩ s} γ f ] refl) (u [ back ∘ reaching {r = r} {r' ∩ s} γ f ] refl)
    λ Ω δ k f' → h Ω (γ ∘ δ) (simple-∘ g k) (both {r = r [ γ ∘ δ ]I} {r' [ γ ∘ δ ]I} (cong (_[ δ ]I) f) f')

-- What is needed about a place, so that the operations on places keep it
Covered : (Ψ : Cube) → Int (cube Ψ) → Prop
Covered Ψ r = ∀ Φ (γ : Φ ⇒ Ψ) → Simple Φ Ψ γ → Two (Decides Φ (r [ γ ]I)) (Decides Φ (opposite (r [ γ ]I)))

covered-plain : {r : Int (cube Ψ)} → Plain Ψ r → Covered Ψ r
covered-plain l Φ γ g = by (kind (plain-replaced l g))
  where
  by : {r : Int (cube Φ)} → Kind Φ r → Two (Decides Φ r) (Decides Φ (opposite r))
  by (at-the-start e) = decides-start e , decides-finish (cong opposite e)
  by (at-the-finish e) = decides-finish e , decides-start (cong opposite e)
  by (between a b) = decides-put b , decides-opposite a

covered-opposite : {r : Int (cube Ψ)} → Covered Ψ r → Covered Ψ (opposite r)
covered-opposite c Φ γ g = two-second (c Φ γ g) , two-first (c Φ γ g)

covered-∪ : {r s : Int (cube Ψ)} → Covered Ψ r → Covered Ψ s → Covered Ψ (r ∪ s)
covered-∪ {r = r} {s} c d Φ γ g = decides-∪ {r = r [ γ ]I} {s [ γ ]I} (two-first (c Φ γ g)) (two-first (d Φ γ g)) ,
  decides-∩ {r = opposite (r [ γ ]I)} {opposite (s [ γ ]I)} (two-second (c Φ γ g)) (λ Ω δ k → two-second (d Ω (γ ∘ δ) (simple-∘ g k)))

covered-∩ : {r s : Int (cube Ψ)} → Covered Ψ r → Covered Ψ s → Covered Ψ (r ∩ s)
covered-∩ {r = r} {s} c d Φ γ g = decides-∩ {r = r [ γ ]I} {s [ γ ]I} (two-first (c Φ γ g)) (λ Ω δ k → two-first (d Ω (γ ∘ δ) (simple-∘ g k))) ,
  decides-∪ {r = opposite (r [ γ ]I)} {opposite (s [ γ ]I)} (two-second (c Φ γ g)) (two-second (d Φ γ g))
