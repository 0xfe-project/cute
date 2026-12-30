import Core.Term

namespace Core

open Place Term

abbrev Context := List Term

inductive Holds : Context → Nat → Term → Prop
  | newest {g a} : Holds (a :: g) 0 a.weaken
  | older {g a b n} : Holds g n a → Holds (b :: g) (n + 1) a.weaken

abbrev lift (g : Context) : Context := g.map lifted

/-- `Equal g s t a`: in the context `g`, `s` and `t` are equal elements of the type `a`.
That `s` has the type `a` is `s` being equal to itself. Types are the elements of universes. -/
inductive Equal : Context → Term → Term → Term → Prop
  | symm {g s t a} : Equal g s t a → Equal g t s a
  | trans {g s t u a} : Equal g s t a → Equal g t u a → Equal g s u a
  | conv {g s t a b l} : Equal g s t a → Equal g a b (univ l) → Equal g s t b
  | cumul {g a b l m} : Equal g a b (univ l) → l ≤ m → Equal g a b (univ m)
  | var {g n a} : Holds g n a → Equal g (var n) (var n) a
  | univ {g l m} : l < m → Equal g (univ l) (univ l) (univ m)
  | nat {g l} : Equal g nat nat (univ l)
  | zero {g} : Equal g zero zero nat
  | suc {g n n'} : Equal g n n' nat → Equal g (suc n) (suc n') nat
  | recur {g c c' z z' f f' n n' l} :
      Equal (nat :: g) c c' (univ l) → Equal g z z' (c.at zero) → Equal g f f' (pi nat (pi c c.next)) →
      Equal g n n' nat → Equal g (recur c z f n) (recur c' z' f' n') (c.at n)
  | pi {g a a' b b' l} : Equal g a a' (univ l) → Equal (a :: g) b b' (univ l) → Equal g (pi a b) (pi a' b') (univ l)
  | lam {g a a' b t t' l m} : Equal g a a' (univ l) → Equal (a :: g) b b (univ m) → Equal (a :: g) t t' b →
      Equal g (lam a t) (lam a' t') (pi a b)
  | app {g a b f f' u u' l} : Equal (a :: g) b b (univ l) → Equal g f f' (pi a b) → Equal g u u' a →
      Equal g (app f u) (app f' u') (b.at u)
  | sigma {g a a' b b' l} : Equal g a a' (univ l) → Equal (a :: g) b b' (univ l) →
      Equal g (sigma a b) (sigma a' b') (univ l)
  | pair {g a a' b b' u u' v v' l} : Equal g a a' (univ l) → Equal (a :: g) b b' (univ l) → Equal g u u' a →
      Equal g v v' (b.at u) → Equal g (pair a b u v) (pair a' b' u' v') (sigma a b)
  | first {g a b p p' l} : Equal g a a (univ l) → Equal g p p' (sigma a b) → Equal g (first p) (first p') a
  | second {g a b p p' l} : Equal g a a (univ l) → Equal (a :: g) b b (univ l) → Equal g p p' (sigma a b) →
      Equal g (second p) (second p') (b.at (first p))
  | path {g e e' x x' y y' l} : Equal (lift g) e e' (univ l) → Equal g x x' (e.atPlace start) →
      Equal g y y' (e.atPlace finish) → Equal g (path e x y) (path e' x' y') (univ l)
  | along {g e t t' l} : Equal (lift g) e e (univ l) → Equal (lift g) t t' e →
      Equal g (along t) (along t') (path e (t.atPlace start) (t.atPlace finish))
  | point {g e x x' y y' p p' r r' l} : Agree r r' → Equal (lift g) e e (univ l) → Equal g x x' (e.atPlace start) →
      Equal g y y' (e.atPlace finish) → Equal g p p' (path e x y) → Equal g (point x y p r) (point x' y' p' r') (e.atPlace r)
  | beta {g a b t u} : Equal (a :: g) t t b → Equal g u u a → Equal g (app (lam a t) u) (t.at u) (b.at u)
  | first_pair {g a b u v} : Equal g u u a → Equal g (first (pair a b u v)) u a
  | second_pair {g a b u v} : Equal g v v (b.at u) → Equal g (second (pair a b u v)) v (b.at u)
  | recur_zero {g c z f} : Equal g z z (c.at zero) → Equal g (recur c z f zero) z (c.at zero)
  | recur_suc {g c z f n l} : Equal (nat :: g) c c (univ l) → Equal g z z (c.at zero) →
      Equal g f f (pi nat (pi c c.next)) → Equal g n n nat →
      Equal g (recur c z f (suc n)) (app (app f n) (recur c z f n)) (c.at (suc n))
  | point_along {g e t r} : Equal (lift g) t t e →
      Equal g (point (t.atPlace start) (t.atPlace finish) (along t) r) (t.atPlace r) (e.atPlace r)
  | point_start {g e x y p} : Equal g x x (e.atPlace start) → Equal g p p (path e x y) →
      Equal g (point x y p start) x (e.atPlace start)
  | point_finish {g e x y p} : Equal g y y (e.atPlace finish) → Equal g p p (path e x y) →
      Equal g (point x y p finish) y (e.atPlace finish)
  | by_values {g a b s t l} : Equal g a a (univ l) → Equal g s s (pi a b) → Equal g t t (pi a b) →
      Equal (a :: g) (app s.weaken (var 0)) (app t.weaken (var 0)) b → Equal g s t (pi a b)
  | by_parts {g a b s t} : Equal g s s (sigma a b) → Equal g t t (sigma a b) → Equal g (first s) (first t) a →
      Equal g (second s) (second t) (b.at (first s)) → Equal g s t (sigma a b)
  | by_points {g e x y s t} : Equal g s s (path e x y) → Equal g t t (path e x y) →
      Equal (lift g) (point x.lifted y.lifted s.lifted (dim 0)) (point x.lifted y.lifted t.lifted (dim 0)) e →
      Equal g s t (path e x y)

abbrev Typed (g : Context) (t a : Term) : Prop := Equal g t t a

inductive Formed : Context → Prop
  | nil : Formed []
  | cons {g a l} : Formed g → Typed g a (univ l) → Formed (a :: g)

end Core
