import Core.Place

namespace Core

open Place

/-- Universes, natural numbers, functions, pairs and paths.
Variables for terms and variables for places are numbered separately. -/
inductive Term where
  | var (n : Nat)
  | univ (l : Nat)
  | nat
  | zero
  | suc (t : Term)
  | recur (c z f n : Term)
  | pi (a b : Term)
  | lam (a t : Term)
  | app (f t : Term)
  | sigma (a b : Term)
  | pair (a b s t : Term)
  | first (p : Term)
  | second (p : Term)
  | path (e x y : Term)
  | along (t : Term)
  | point (x y p : Term) (r : Place)

def under (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

def nextDim (n : Nat) : Place := dim (n + 1)

def below (q : Nat → Place) : Nat → Place
  | 0 => dim 0
  | n + 1 => (q n).placed nextDim

namespace Term

@[simp] def rename (q : Nat → Place) (r : Nat → Nat) : Term → Term
  | var n => var (r n)
  | univ l => univ l
  | nat => nat
  | zero => zero
  | suc t => suc (t.rename q r)
  | recur c z f n => recur (c.rename q (under r)) (z.rename q r) (f.rename q r) (n.rename q r)
  | pi a b => pi (a.rename q r) (b.rename q (under r))
  | lam a t => lam (a.rename q r) (t.rename q (under r))
  | app f t => app (f.rename q r) (t.rename q r)
  | sigma a b => sigma (a.rename q r) (b.rename q (under r))
  | pair a b s t => pair (a.rename q r) (b.rename q (under r)) (s.rename q r) (t.rename q r)
  | first p => first (p.rename q r)
  | second p => second (p.rename q r)
  | path e x y => path (e.rename (below q) r) (x.rename q r) (y.rename q r)
  | along t => along (t.rename (below q) r)
  | point x y p s => point (x.rename q r) (y.rename q r) (p.rename q r) (s.placed q)

def weaken (t : Term) : Term := t.rename dim (· + 1)

def lifted (t : Term) : Term := t.rename nextDim id

end Term

open Term

def beneath (z : Nat → Term) : Nat → Term
  | 0 => var 0
  | n + 1 => (z n).weaken

def beside (z : Nat → Term) (n : Nat) : Term := (z n).lifted

namespace Term

@[simp] def subst (q : Nat → Place) (z : Nat → Term) : Term → Term
  | var n => z n
  | univ l => univ l
  | nat => nat
  | zero => zero
  | suc t => suc (t.subst q z)
  | recur c d f n => recur (c.subst q (beneath z)) (d.subst q z) (f.subst q z) (n.subst q z)
  | pi a b => pi (a.subst q z) (b.subst q (beneath z))
  | lam a t => lam (a.subst q z) (t.subst q (beneath z))
  | app f t => app (f.subst q z) (t.subst q z)
  | sigma a b => sigma (a.subst q z) (b.subst q (beneath z))
  | pair a b s t => pair (a.subst q z) (b.subst q (beneath z)) (s.subst q z) (t.subst q z)
  | first p => first (p.subst q z)
  | second p => second (p.subst q z)
  | path e x y => path (e.subst (below q) (beside z)) (x.subst q z) (y.subst q z)
  | along t => along (t.subst (below q) (beside z))
  | point x y p s => point (x.subst q z) (y.subst q z) (p.subst q z) (s.placed q)

end Term

def withTerm (z : Nat → Term) (u : Term) : Nat → Term
  | 0 => u
  | n + 1 => z n

def withPlace (q : Nat → Place) (r : Place) : Nat → Place
  | 0 => r
  | n + 1 => q n

def Term.at (t u : Term) : Term := t.subst dim (withTerm var u)

def Term.atPlace (t : Term) (r : Place) : Term := t.subst (withPlace dim r) var

theorem below_below (q p : Nat → Place) :
    (fun n => (below p n).placed (below q)) = below (fun n => (p n).placed q) := by
  funext n; cases n <;> simp [below, nextDim]

theorem below_dim : below dim = dim := by
  funext n; cases n <;> simp [below, nextDim]

theorem under_under (r s : Nat → Nat) : (fun n => under r (under s n)) = under (fun n => r (s n)) := by
  funext n; cases n <;> rfl

theorem rename_rename (t : Term) : ∀ (q r p s),
    (t.rename p s).rename q r = t.rename (fun n => (p n).placed q) (fun n => r (s n)) := by
  induction t <;> intros <;> simp_all [below_below, under_under]

theorem subst_rename (t : Term) : ∀ (q z p s),
    (t.rename p s).subst q z = t.subst (fun n => (p n).placed q) (fun n => z (s n)) := by
  have h (z : Nat → Term) (s : Nat → Nat) : (fun n => beneath z (under s n)) = beneath (fun n => z (s n)) := by
    funext n; cases n <;> rfl
  have k (z : Nat → Term) (s : Nat → Nat) : (fun n => beside z (s n)) = beside (fun n => z (s n)) := rfl
  induction t <;> intros <;> simp_all [below_below]

theorem rename_subst (t : Term) : ∀ (q r p z),
    (t.subst p z).rename q r = t.subst (fun n => (p n).placed q) (fun n => (z n).rename q r) := by
  have h (q r) (z : Nat → Term) :
      (fun n => (beneath z n).rename q (under r)) = beneath (fun n => (z n).rename q r) := by
    funext n; cases n <;> simp [beneath, weaken, rename_rename, under]
  have k (q r) (z : Nat → Term) :
      (fun n => (beside z n).rename (below q) r) = beside (fun n => (z n).rename q r) := by
    funext n; simp [beside, lifted, rename_rename, nextDim, below]
  induction t <;> intros <;> simp_all [below_below]

theorem subst_subst (t : Term) : ∀ (q z p w),
    (t.subst p w).subst q z = t.subst (fun n => (p n).placed q) (fun n => (w n).subst q z) := by
  have h (q z) (w : Nat → Term) :
      (fun n => (beneath w n).subst q (beneath z)) = beneath (fun n => (w n).subst q z) := by
    funext n; cases n <;> simp [beneath, weaken, subst_rename, rename_subst]
  have k (q z) (w : Nat → Term) :
      (fun n => (beside w n).subst (below q) (beside z)) = beside (fun n => (w n).subst q z) := by
    funext n; simp [beside, lifted, subst_rename, rename_subst, nextDim, below]
  induction t <;> intros <;> simp_all [below_below]

theorem subst_var (t : Term) : t.subst dim var = t := by
  have h : beneath var = var := by funext n; cases n <;> rfl
  have k : beside var = var := by funext n; rfl
  induction t <;> simp_all [below_dim]

theorem weaken_at (t u : Term) : t.weaken.at u = t := by
  simp [weaken, Term.at, subst_rename, withTerm, subst_var]

theorem lifted_atPlace (t : Term) (r : Place) : t.lifted.atPlace r = t := by
  simp only [lifted, atPlace, subst_rename, nextDim, placed, withPlace]
  exact subst_var t

theorem weaken_withTerm (q z) (u t : Term) : t.weaken.subst q (withTerm z u) = t.subst q z := by
  simp [weaken, subst_rename, withTerm]

theorem lifted_withPlace (q z) (r : Place) (t : Term) : t.lifted.subst (withPlace q r) z = t.subst q z := by
  simp only [lifted, subst_rename, nextDim, placed, withPlace]; rfl

theorem at_withTerm (q z) (u t : Term) : (t.subst q (beneath z)).at u = t.subst q (withTerm z u) := by
  rw [Term.at, subst_subst]
  congr 1
  · funext n; simp
  · funext n; cases n
    · rfl
    · exact weaken_at _ u

theorem at_withPlace (q z) (r : Place) (t : Term) :
    (t.subst (below q) (beside z)).atPlace r = t.subst (withPlace q r) z := by
  rw [atPlace, subst_subst]
  congr 1
  · funext n; cases n <;> simp [below, withPlace, nextDim]
  · funext n; exact lifted_atPlace _ r

theorem subst_at (q z) (t u : Term) : (t.at u).subst q z = t.subst q (withTerm z (u.subst q z)) := by
  rw [Term.at, subst_subst]
  congr 1
  funext n; cases n <;> rfl

theorem subst_atPlace (q z) (t : Term) (r : Place) :
    (t.atPlace r).subst q z = t.subst (withPlace q (r.placed q)) z := by
  rw [atPlace, subst_subst]
  congr 1
  funext n; cases n <;> rfl

/-- `c`, which is about a number, as a statement about the next number, below the result for the first. -/
def Term.next (c : Term) : Term := c.subst dim fun | 0 => suc (var 1) | n + 1 => var (n + 2)

theorem next_subst (q z) (m u c : Term) :
    ((c.next.subst q (beneath (beneath z))).subst dim (beneath (withTerm var m))).at u =
      c.subst q (withTerm z (suc m)) := by
  rw [at_withTerm, Term.next, subst_subst, subst_subst]
  congr 1
  · funext n; simp
  · funext n; cases n with
    | zero => simp [beneath, weaken, withTerm]
    | succ n => simp [beneath, weaken, subst_rename, withTerm, subst_var]

end Core
