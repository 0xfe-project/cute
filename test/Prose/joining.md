# Joining

Some prose, with `p` in it.

```cute
open import Builtin.Path

joined {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c
joined i <= box
  i = 0 ↦ refl
  i = 1 ↦ q
  ────────────
  p i
```

```sh
cute check joining.md
```

```cute
namespace Twice where
  again {A : Type ℓ} {a b : A} (p : a ≡ b) : a ≡ b
  again => joined p refl

along {A : Type ℓ} {a b : A} (p : a ≡ b) : PathP (a ≡ p ◌) refl p
along j i => p (i ∧ j)

swapped {A : Type ℓ} (i : A) (f : A → A → A) (p : i ≡ i) : (A → A → A) × (i ≡ i)
swapped => (f ◌ ◌) , (p ◌)

#refuse
  wrong {A : Type ℓ} (a b : A) : a ≡ b
  wrong => refl
```
