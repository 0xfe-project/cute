module Terms.Gluing where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Terms.Equivalences
open import Terms.Carrying

-- Where sides finish, over the face they are given on
sides-end : {r : Int Γ} {s : Int (Γ ▷I)} → s ≡ r [ pI ]I → Sub (Γ ▷F r) (Γ ▷I ▷F s)
sides-end c = (pF ,I finish) ,F trans (cong (_[ pF ,I finish ]I) c) on-face

-- The line of the sides from where they finish back to where they start
sides-back : {r : Int Γ} {s : Int (Γ ▷I)} → s ≡ r [ pI ]I → Sub (Γ ▷F r ▷I) (Γ ▷I ▷F s)
sides-back c = ((pF ∘ pI) ,I turned qI) ,F trans (cong (_[ (pF ∘ pI) ,I turned qI ]I) c) (cong (_[ pI ]I) on-face)

-- Where a gluing comes from. In the first kind, two types are given with an equivalence on a face.
-- In the second kind, a type is composed with sides, which are lines of types.
data Source (Γ : Con) (i : Nat) : Set where
  given : (r : Int Γ) (T : Ty (Γ ▷F r) i) (B : Ty Γ i) → Tm (Γ ▷F r) (Equivalence T (B [ pF ]T)) → Source Γ i
  composed : (r : Int Γ) {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (A : Ty (Γ ▷I ▷F s) i) (B : Ty Γ i) → B [ pF {r = r} ]T ≡ A [ sides-start c ]T → Source Γ i

infixl 40 _[_]ˢ
_[_]ˢ : Source Γ i → Sub Δ Γ → Source Δ i
given r T B e [ σ ]ˢ = given (r [ σ ]I) (T [ σ ↑F ]T) (B [ σ ]T) (e [ σ ↑F ] refl)
composed r {s} c A B b [ σ ]ˢ = composed (r [ σ ]I) {s [ σ ↑I ]I} (cong (_[ σ ↑I ]I) c) (A [ σ ↑I ↑F ]T) (B [ σ ]T) (cong (_[ σ ↑F ]T) b)

[id]ˢ : (x : Source Γ i) → x [ id ]ˢ ≡ x
[id]ˢ (given r T B e) = refl
[id]ˢ (composed r c A B b) = refl

[∘]ˢ : (x : Source Γ i) (σ : Sub Δ Γ) (δ : Sub Θ Δ) → x [ σ ]ˢ [ δ ]ˢ ≡ x [ σ ∘ δ ]ˢ
[∘]ˢ (given r T B e) σ δ = refl
[∘]ˢ (composed r c A B b) σ δ = refl
{-# REWRITE [id]ˢ [∘]ˢ #-}

-- The map of the second kind goes back along the sides.
back-map : (r : Int Γ) {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (A : Ty (Γ ▷I ▷F s) i) (B : Ty Γ i) → B [ pF {r = r} ]T ≡ A [ sides-start c ]T → Tm (Γ ▷F r) (Arrow (A [ sides-end c ]T) (B [ pF ]T))
back-map r c A B b = along-map (A [ sides-back c ]T) {B [ pF ]T} b refl

-- What a source gives: a face, a type on it, a type on the whole context, and a map between them on the face
data Gives {Γ : Con} {i : Nat} : Source Γ i → (r : Int Γ) (T : Ty (Γ ▷F r) i) (B : Ty Γ i) → Tm (Γ ▷F r) (Arrow T (B [ pF ]T)) → Prop where
  gives-given : ∀ {r T B e} → Gives (given r T B e) r T B (map-of e)
  gives-composed : ∀ {r s} {c : s ≡ r [ pI ]I} {A B b} → Gives (composed r {s} c A B b) r (A [ sides-end c ]T) B (back-map r c A B b)

gives[] : ∀ {x : Source Γ i} {r T B m} → Gives x r T B m → (σ : Sub Δ Γ) → Gives (x [ σ ]ˢ) (r [ σ ]I) (T [ σ ↑F ]T) (B [ σ ]T) (m [ σ ↑F ] refl)
gives[] gives-given σ = gives-given
gives[] gives-composed σ = gives-composed

record Gluing (Γ : Con) (i : Nat) : Set where
  constructor gluing
  field
    source : Source Γ i
    face : Int Γ
    on : Ty (Γ ▷F face) i
    under : Ty Γ i
    map : Tm (Γ ▷F face) (Arrow on (under [ pF ]T))
    gives : Gives source face on under map
open Gluing public

infixl 40 _[_]ᴳ
_[_]ᴳ : Gluing Γ i → Sub Δ Γ → Gluing Δ i
g [ σ ]ᴳ = gluing (source g [ σ ]ˢ) (face g [ σ ]I) (on g [ σ ↑F ]T) (under g [ σ ]T) (map g [ σ ↑F ] refl) (gives[] (gives g) σ)

given-by : (r : Int Γ) (T : Ty (Γ ▷F r) i) (B : Ty Γ i) → Tm (Γ ▷F r) (Equivalence T (B [ pF ]T)) → Gluing Γ i
given-by r T B e = gluing (given r T B e) r T B (map-of e) gives-given

composed-by : (r : Int Γ) {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (A : Ty (Γ ▷I ▷F s) i) (B : Ty Γ i) → B [ pF {r = r} ]T ≡ A [ sides-start c ]T → Gluing Γ i
composed-by r {s} c A B b = gluing (composed r {s} c A B b) r (A [ sides-end c ]T) B (back-map r c A B b) gives-composed
