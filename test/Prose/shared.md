# Constructors of one name

```cute
open import Cute.Data.Bool

right ◌and◌

data Test : Type 0 where
  either : (b : Bool) → Test
  ◌and◌ : (p q : Test) → Test

data Claim : Type 0 where
  either : (b : Bool) → Claim
  ◌and◌ : (p q : Claim) → Claim

claimed : Test → Claim
claimed t <= elim t
  (either b) => either b
  (p and q) => claimed p and claimed q
```

A row that begins with a bracket binds names, used after it or not:

```cute
open import Cute.Data.Nat

data Tree : Type 0 where
  leaf : (n : ℕ) → Tree
  fork : (a b : Tree) → Tree

forks : Tree → ℕ
forks t <= elim t
  (fork a b) => 1
  (leaf a) => a
```
