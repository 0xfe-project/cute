import Core.Canonical

namespace Core.Examples

open Term Place

variable {g : Context}

def one : Term := suc zero

def addOne : Term := lam nat (lam nat (suc (var 0)))

def sum (m n : Term) : Term := recur nat m addOne n

theorem one_typed : Typed g one nat := .suc .zero

theorem add_one_typed : Typed g addOne (pi nat (pi nat nat)) :=
  .lam (l := 0) (m := 0) .nat (.pi .nat .nat) (.lam (l := 0) (m := 0) .nat .nat (.suc (.var .newest)))

theorem sum_typed {m n : Term} (h : Typed g m nat) (k : Typed g n nat) : Typed g (sum m n) nat :=
  .recur (l := 0) (c := nat) .nat h add_one_typed k

theorem one_and_one : Equal g (sum one one) (suc one) nat := by
  have r : Typed g (sum one zero) nat := sum_typed one_typed .zero
  have a : Equal g (app addOne zero) (lam nat (suc (var 0))) (pi nat nat) :=
    .beta (a := nat) (b := pi nat nat) (.lam (l := 0) (m := 0) .nat .nat (.suc (.var .newest))) .zero
  have b : Equal g (app (app addOne zero) (sum one zero)) (app (lam nat (suc (var 0))) (sum one zero)) nat :=
    .app (a := nat) (b := nat) (l := 0) .nat a r
  have c : Equal g (app (lam nat (suc (var 0))) (sum one zero)) (suc (sum one zero)) nat :=
    .beta (a := nat) (b := nat) (.suc (.var .newest)) r
  have d : Equal g (sum one zero) one nat := .recur_zero (c := nat) one_typed
  have e : Equal g (sum one one) (app (app addOne zero) (sum one zero)) nat :=
    .recur_suc (c := nat) (l := 0) .nat one_typed add_one_typed .zero
  exact e.trans (b.trans (c.trans (.suc d)))

/-- Functions `f` and `g` on numbers and, for every number `x`, a path from `f x` to `g x`. -/
def pointwise : Context :=
  [pi nat (path nat (app (var 2) (var 0)) (app (var 1) (var 0))), pi nat nat, pi nat nat]

theorem pointwise_formed : Formed pointwise :=
  .cons (l := 0) (.cons (l := 0) (.cons (l := 0) .nil (.pi .nat .nat)) (.pi .nat .nat))
    (.pi .nat (.path (e := nat) .nat
      (.app (a := nat) (b := nat) (l := 0) .nat (.var (.older (.older .newest))) (.var .newest))
      (.app (a := nat) (b := nat) (l := 0) .nat (.var (.older .newest)) (.var .newest))))

def together (r : Place) : Term :=
  lam nat (point (app (var 3) (var 0)) (app (var 2) (var 0)) (app (var 1) (var 0)) r)

theorem apply_typed {f x : Term} (h : Typed g f (pi nat nat)) (k : Typed g x nat) : Typed g (app f x) nat :=
  .app (a := nat) (b := nat) (l := 0) .nat h k

theorem inside : Typed (nat :: pointwise) (app (var 1) (var 0)) (path nat (app (var 3) (var 0)) (app (var 2) (var 0))) :=
  .app (a := nat) (b := path nat (app (var 4) (var 0)) (app (var 3) (var 0))) (l := 0)
    (.path (e := nat) .nat (apply_typed (.var (.older (.older (.older (.older .newest))))) (.var .newest))
      (apply_typed (.var (.older (.older (.older .newest)))) (.var .newest)))
    (.var (.older .newest)) (.var .newest)

theorem left_typed : Typed (nat :: pointwise) (app (var 3) (var 0)) nat :=
  apply_typed (.var (.older (.older (.older .newest)))) (.var .newest)

theorem right_typed : Typed (nat :: pointwise) (app (var 2) (var 0)) nat :=
  apply_typed (.var (.older (.older .newest))) (.var .newest)

theorem body_typed (r : Place) :
    Typed (nat :: pointwise) (point (app (var 3) (var 0)) (app (var 2) (var 0)) (app (var 1) (var 0)) r) nat :=
  .point (e := nat) (l := 0) .rfl .nat left_typed right_typed inside

theorem together_typed (r : Place) : Typed pointwise (together r) (pi nat nat) :=
  .lam (l := 0) (m := 0) .nat .nat (body_typed r)

/-- A function with the values of a variable is that variable. -/
theorem same_values {n : Nat} {b : Term} (h : Typed pointwise (var n) (pi nat nat))
    (k : Typed (nat :: pointwise) b nat) (k' : Typed (nat :: nat :: pointwise) (b.rename dim (under (· + 1))) nat)
    (back : (b.rename dim (under (· + 1))).at (var 0) = b)
    (e : Equal (nat :: pointwise) b (app (var (n + 1)) (var 0)) nat) : Equal pointwise (lam nat b) (var n) (pi nat nat) := by
  refine .by_values (l := 0) .nat (.lam (l := 0) (m := 0) .nat .nat k) h (.trans ?_ e)
  have := Equal.beta (a := nat) (b := nat) k' (.var .newest)
  rwa [back] at this

/-- Functions with equal values are equal. -/
theorem extensionality : Typed pointwise (along (together (dim 0))) (path (pi nat nat) (var 2) (var 1)) := by
  have deep (r : Place) : Typed (nat :: nat :: pointwise)
      (point (app (var 4) (var 0)) (app (var 3) (var 0)) (app (var 2) (var 0)) r) nat :=
    .point (e := nat) (l := 0) .rfl .nat
      (apply_typed (.var (.older (.older (.older (.older .newest))))) (.var .newest))
      (apply_typed (.var (.older (.older (.older .newest)))) (.var .newest))
      (.app (a := nat) (b := path nat (app (var 5) (var 0)) (app (var 4) (var 0))) (l := 0)
        (.path (e := nat) .nat
          (apply_typed (.var (.older (.older (.older (.older (.older .newest)))))) (.var .newest))
          (apply_typed (.var (.older (.older (.older (.older .newest))))) (.var .newest)))
        (.var (.older (.older .newest))) (.var .newest))
  have a : Equal pointwise (together start) (var 2) (pi nat nat) :=
    same_values (.var (.older (.older .newest))) (body_typed start) (deep start) rfl
      (.point_start (e := nat) left_typed inside)
  have b : Equal pointwise (together finish) (var 1) (pi nat nat) :=
    same_values (.var (.older .newest)) (body_typed finish) (deep finish) rfl
      (.point_finish (e := nat) right_typed inside)
  exact .conv (.along (e := pi nat nat) (t := together (dim 0)) (l := 0) (.pi .nat .nat) (together_typed (dim 0)))
    (.path (l := 0) (e := pi nat nat) (.pi .nat .nat) a b)

end Core.Examples
