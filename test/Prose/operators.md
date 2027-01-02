# Operators

```cute
open import Builtin.Path
open import Builtin.Nat
open import Builtin.Int
open import Builtin.Integer
open import Builtin.List
open import Builtin.Rune
open ℤ

first-two : List Rune
first-two => 'h' ∷ 'é' ∷ nil

same-two : List Rune
same-two => [ 'h' , 'é' ]

swapped-two : List Rune → List Rune
swapped-two others <= elim others
  (x ∷ y ∷ rest) => y ∷ x ∷ rest
  others => others

put-before (x : ℕ) {xs ys : List ℕ} (p : xs ≡ ys) : x ∷ xs ≡ x ∷ ys
put-before => ap (x ∷◌) p

appended : List ℕ → List ℕ → List ℕ
appended => ◌++◌

negated (a b : ℤ) : ℤ
negated => - a - b + - b
```

```cute
data Code : Type 0 where
  skip : Code
  ⟨◌⟩ : (n : ℕ) → Code
  while◌do◌done : (n : ℕ) (body : Code) → Code
  given◌do◌ : (n : ℕ) (body : Code) → Code

swept : Code → Code
swept others <= elim others
  (while n do c done) => given n do while n do ⟨ n ⟩ done
  (given n do c) => c
  others => others

data Left : Type 0 where
  ◌&◌ : (a b : ℕ) → Left

data Right : Type 0 where
  ◌&◌ : (a b : ℕ) → Right

either : Left → ℕ
either (a & b) => a

listed : (xs : List ℕ) → List ℕ ≡ List ℕ → List ℕ
listed => λ (xs : List ℕ) (p : List ℕ ≡ List ℕ) → xs
```
