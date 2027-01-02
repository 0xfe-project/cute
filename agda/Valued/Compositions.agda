import Cubes.Decisions

module Valued.Compositions (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Ways using (arrive; Meeting; compose; compose-plain)
open import Terms.Compositions using (Fitting; fitting; compose-along; plain-along; arrival-meeting)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Covering Variables decisions
open import Valued.Ways Variables decisions

-- Two lines of elements and a base in a line of types, together with their values
record Fittingᵛ {Γ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (r o : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of L [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of L [ pFᵛ {r = o} ↑Iᵛ ]ᵛᵀ))
    (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) : Propω₁ where
  constructor fittingᵛ
  field
    x-start : a [ pFᵛ {r = r} ]ᵛ refl ≡ω x [ ⟨ start ⟩Iᵛ ]ᵛ refl
    y-start : a [ pFᵛ {r = o} ]ᵛ refl ≡ω y [ ⟨ start ⟩Iᵛ ]ᵛ refl
    meet : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → x [ _,Fᵛ_ {r = r} σ f ↑Iᵛ ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ↑Iᵛ ]ᵛ refl

arrive-startsᵛ : {Γ : Conᵛ} (L : Kan (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of L [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → a [ pFᵛ {r = r} ]ᵛ refl ≡ω x [ ⟨ start ⟩Iᵛ ]ᵛ refl →
  transpᵛ L start (unchanging-nowhereᵛ {A = L}) a refl [ pFᵛ {r = r} ]ᵛ refl ≡ω arriveᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x [ ⟨ start ⟩Iᵛ ]ᵛ refl
arrive-startsᵛ {Γ = Γ} L r x a e = transω
  (congω (λ (v : Tmᵛ (Γ ▷Fᵛ r) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = r} ]ᵛᵀ)) → transpᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ}) v refl) e)
  (symω (arrive-startᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x))

arrive-atᵛ : {Γ Δ : Conᵛ} (L : Kan (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of L [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ)) (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Δ ⌋) →
  arriveᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x [ _,Fᵛ_ {r = r} σ f ,Iᵛ k ]ᵛ refl ≡ω arriveᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (x [ _,Fᵛ_ {r = r} σ f ↑Iᵛ ]ᵛ refl) [ ⟨ k ⟩Iᵛ ]ᵛ refl
arrive-atᵛ L r x σ f k = moved-terms ⟨ k ⟩Iᵛ (arrive-moved (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x (_,Fᵛ_ {r = r} σ f))

module _ {Γ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (r o : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of L [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of L [ pFᵛ {r = o} ↑Iᵛ ]ᵛᵀ))
    (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (w : Fittingᵛ L r o x y a) where
  private
    x-arrives = arriveᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x
    y-arrives = arriveᵛ (L [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) y
    base = transpᵛ L start (unchanging-nowhereᵛ {A = L}) a refl
    end = L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ

  arrival-meetingᵛ : Meetingᵛ end r o x-arrives y-arrives base
  arrival-meetingᵛ = meetingᵛ (arrive-startsᵛ L r x a (Fittingᵛ.x-start w)) (arrive-startsᵛ L o y a (Fittingᵛ.y-start w))
    λ {Δ} σ k f g → transω (arrive-atᵛ L r x σ f k) (transω
      (congω (λ (v : Tmᵛ (Δ ▷Iᵛ) (type-of L [ σ ↑Iᵛ ]ᵛᵀ)) → arriveᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) v [ ⟨ k ⟩Iᵛ ]ᵛ refl) (Fittingᵛ.meet w σ f g)) (symω (arrive-atᵛ L o y σ g k)))

  -- The meeting for the terms, where the lines are written as terms
  plain-meeting : Fitting ⌊ type-of L ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ → Meeting ⌊ type-of end ⌋ᵀ r o ⌊ x-arrives ⌋ᵗ ⌊ y-arrives ⌋ᵗ ⌊ base ⌋ᵗ
  plain-meeting w' = as-given (syn-arrive (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) {x}) (syn-arrive (L [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) {y}) (arrival-meeting ⌊ type-of L ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w')
    where
    as-given : ∀ {u u' v v'} → u ≡ u' → v ≡ v' → Meeting ⌊ type-of end ⌋ᵀ r o u' v' ⌊ base ⌋ᵗ → Meeting ⌊ type-of end ⌋ᵀ r o u v ⌊ base ⌋ᵗ
    as-given refl refl m = m

  opaque
    unfolding compose-along

    compose-alongᵛ : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    compose-alongᵛ = composeᵛ end r o x-arrives y-arrives base arrival-meetingᵛ

    compose-along-firstᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → compose-alongᵛ [ σ ]ᵛ refl ≡ω x [ _,Fᵛ_ {r = r} σ f ,Iᵛ finish ]ᵛ refl
    compose-along-firstᵛ σ f = transω (compose-first end r o x-arrives y-arrives base arrival-meetingᵛ σ f) (moved-terms (_,Fᵛ_ {r = r} σ f) (arrive-finishᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x))

    compose-along-secondᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → compose-alongᵛ [ σ ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ,Iᵛ finish ]ᵛ refl
    compose-along-secondᵛ σ g = transω (compose-second end r o x-arrives y-arrives base arrival-meetingᵛ σ g) (moved-terms (_,Fᵛ_ {r = o} σ g) (arrive-finishᵛ (L [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) y))

    syn-compose-along : (w' : Fitting ⌊ type-of L ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ) → ⌊ compose-alongᵛ ⌋ᵗ ≡ compose-along ⌊ type-of L ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w'
    syn-compose-along w' = trans (syn-compose end r o x-arrives y-arrives base arrival-meetingᵛ (plain-meeting w'))
      (same (syn-arrive (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) {x}) (syn-arrive (L [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) {y}) (plain-meeting w') (arrival-meeting ⌊ type-of L ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w'))
      where
      same : ∀ {u u' v v'} → u ≡ u' → v ≡ v' → (m : Meeting ⌊ type-of end ⌋ᵀ r o u v ⌊ base ⌋ᵗ) (m' : Meeting ⌊ type-of end ⌋ᵀ r o u' v' ⌊ base ⌋ᵗ) → compose ⌊ type-of end ⌋ᵀ r o u v ⌊ base ⌋ᵗ m ≡ compose ⌊ type-of end ⌋ᵀ r o u' v' ⌊ base ⌋ᵗ m'
      same refl refl m m' = refl

    plain-alongᵛ : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    plain-alongᵛ = compose-plainᵛ end r o x-arrives y-arrives base arrival-meetingᵛ

    plain-along-firstᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → plain-alongᵛ [ σ ]ᵛ refl ≡ω x [ _,Fᵛ_ {r = r} σ f ,Iᵛ finish ]ᵛ refl
    plain-along-firstᵛ σ f = transω (compose-plain-firstᵛ end r o x-arrives y-arrives base arrival-meetingᵛ σ f) (moved-terms (_,Fᵛ_ {r = r} σ f) (arrive-finishᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x))

    plain-along-secondᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → plain-alongᵛ [ σ ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ,Iᵛ finish ]ᵛ refl
    plain-along-secondᵛ σ g = transω (compose-plain-secondᵛ end r o x-arrives y-arrives base arrival-meetingᵛ σ g) (moved-terms (_,Fᵛ_ {r = o} σ g) (arrive-finishᵛ (L [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) y))

    syn-plain-along : (w' : Fitting ⌊ type-of L ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ) → ⌊ plain-alongᵛ ⌋ᵗ ≡ plain-along ⌊ type-of L ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w'
    syn-plain-along w' = trans (syn-compose-plain end r o x-arrives y-arrives base arrival-meetingᵛ (plain-meeting w'))
      (same (syn-arrive (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) {x}) (syn-arrive (L [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) {y}) (plain-meeting w') (arrival-meeting ⌊ type-of L ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w'))
      where
      same : ∀ {u u' v v'} → u ≡ u' → v ≡ v' → (m : Meeting ⌊ type-of end ⌋ᵀ r o u v ⌊ base ⌋ᵗ) (m' : Meeting ⌊ type-of end ⌋ᵀ r o u' v' ⌊ base ⌋ᵗ) → compose-plain ⌊ type-of end ⌋ᵀ r o u v ⌊ base ⌋ᵗ m ≡ compose-plain ⌊ type-of end ⌋ᵀ r o u' v' ⌊ base ⌋ᵗ m'
      same refl refl m m' = refl

module _ {Γ : Conᵛ} (L : Kan (Γ ▷Iᵛ) i) (r o : Int ⌊ Γ ⌋) {x x' : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of L [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ)} {y y' : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of L [ pFᵛ {r = o} ↑Iᵛ ]ᵛᵀ)} {a a' : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} where
  same-along : x ≡ω x' → y ≡ω y' → a ≡ω a' → (w : Fittingᵛ L r o x y a) (w' : Fittingᵛ L r o x' y' a') → compose-alongᵛ L r o x y a w ≡ω compose-alongᵛ L r o x' y' a' w'
  same-along refl refl refl w w' = refl

  same-plain-along : x ≡ω x' → y ≡ω y' → a ≡ω a' → (w : Fittingᵛ L r o x y a) (w' : Fittingᵛ L r o x' y' a') → plain-alongᵛ L r o x y a w ≡ω plain-alongᵛ L r o x' y' a' w'
  same-plain-along refl refl refl w w' = refl

module _ {Γ Δ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (r o : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of L [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of L [ pFᵛ {r = o} ↑Iᵛ ]ᵛᵀ))
    (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (w : Fittingᵛ L r o x y a) (σ : Subᵛ Δ Γ)
    (w' : Fittingᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl)) where
  private
    x-arrives = arriveᵛ (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x
    y-arrives = arriveᵛ (L [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) y
    base = transpᵛ L start (unchanging-nowhereᵛ {A = L}) a refl
    end = L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ
    m = arrival-meetingᵛ L r o x y a w
    m' = arrival-meetingᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w'
    x-arrives-moved = arrive-moved (L [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) x (_↑Fᵛ {r = r} σ)
    y-arrives-moved = arrive-moved (L [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) y (_↑Fᵛ {r = o} σ)

    moved-meeting : ∀ {x' y'} → x-arrives [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl ≡ω x' → y-arrives [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl ≡ω y' → Meetingᵛ (end [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x' y' (base [ σ ]ᵛ refl) →
      Meetingᵛ (end [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x-arrives [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y-arrives [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (base [ σ ]ᵛ refl)
    moved-meeting refl refl m = m

  opaque
    unfolding compose-alongᵛ

    along-moved : compose-alongᵛ L r o x y a w [ σ ]ᵛ refl ≡ω compose-alongᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w'
    along-moved = transω (compose-moved end r o x-arrives y-arrives base m σ (moved-meeting x-arrives-moved y-arrives-moved m')) (same-compose (end [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x-arrives-moved y-arrives-moved refl (moved-meeting x-arrives-moved y-arrives-moved m') m')

    plain-along-moved : plain-alongᵛ L r o x y a w [ σ ]ᵛ refl ≡ω plain-alongᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w'
    plain-along-moved = transω (compose-plain-moved end r o x-arrives y-arrives base m σ (moved-meeting x-arrives-moved y-arrives-moved m')) (same-plain x-arrives-moved y-arrives-moved (moved-meeting x-arrives-moved y-arrives-moved m') m')
      where
      same-plain : ∀ {x x' y y'} → x ≡ω x' → y ≡ω y' → (w : Meetingᵛ (end [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x y (base [ σ ]ᵛ refl)) (w' : Meetingᵛ (end [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x' y' (base [ σ ]ᵛ refl)) →
        compose-plainᵛ (end [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x y (base [ σ ]ᵛ refl) w ≡ω compose-plainᵛ (end [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x' y' (base [ σ ]ᵛ refl) w'
      same-plain refl refl w w' = refl

module _ {Γ Δ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (r o : Int ⌊ Γ ⌋) {x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of L [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ)} {y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of L [ pFᵛ {r = o} ↑Iᵛ ]ᵛᵀ)}
    {a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} (w : Fittingᵛ L r o x y a) (σ : Subᵛ Δ Γ) where
  private
    L' = L [ σ ↑Iᵛ ]ᴷᵛ
    r' = r [ ⌊ σ ⌋ˢ ]I
    o' = o [ ⌊ σ ⌋ˢ ]I

    fitting-back : ∀ {u u' v v' b b'} → u ≡ω u' → v ≡ω v' → b ≡ω b' → Fittingᵛ L' r' o' u' v' b' → Fittingᵛ L' r' o' u v b
    fitting-back refl refl refl m = m

  -- The same, when the moved sides and base are known in another form
  module _ {x' : Tmᵛ (Δ ▷Fᵛ r' ▷Iᵛ) (type-of L' [ pFᵛ {r = r'} ↑Iᵛ ]ᵛᵀ)} {y' : Tmᵛ (Δ ▷Fᵛ o' ▷Iᵛ) (type-of L' [ pFᵛ {r = o'} ↑Iᵛ ]ᵛᵀ)} {a' : Tmᵛ Δ (type-of L' [ ⟨ start ⟩Iᵛ ]ᵛᵀ)}
      (ex : x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl ≡ω x') (ey : y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl ≡ω y') (ea : a [ σ ]ᵛ refl ≡ω a') (w' : Fittingᵛ L' r' o' x' y' a') where
    along-moved-to : compose-alongᵛ L r o x y a w [ σ ]ᵛ refl ≡ω compose-alongᵛ L' r' o' x' y' a' w'
    along-moved-to = transω (along-moved L r o x y a w σ (fitting-back ex ey ea w')) (same-along L' r' o' ex ey ea (fitting-back ex ey ea w') w')

    plain-along-moved-to : plain-alongᵛ L r o x y a w [ σ ]ᵛ refl ≡ω plain-alongᵛ L' r' o' x' y' a' w'
    plain-along-moved-to = transω (plain-along-moved L r o x y a w σ (fitting-back ex ey ea w')) (same-plain-along L' r' o' ex ey ea (fitting-back ex ey ea w') w')
