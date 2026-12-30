import Core.Fundamental

namespace Core

open Term Place

variable {Q : Prop} {g : Context} {s t a : Term} {n : Nat}

/- Closed terms, for which no stuck term counts as an element -/

theorem closed (d : Equal [] s t a) : Member False a a s t := by
  have h := meant (Q := False) d (W := (dim, var)) (V := (dim, var)) ⟨fun _ => .rfl, fun h => nomatch h⟩
  simpa only [by', subst_var] using h

/-- `t` computes to `n`, one constructor at a time. -/
inductive Counts : Term → Nat → Prop
  | zero {t : Term} : Reaches t zero → Counts t 0
  | suc {t u : Term} {n : Nat} : Reaches t (suc u) → Counts u n → Counts t (n + 1)

theorem Counts.unique {m} (h : Counts t m) : ∀ {n}, Counts t n → m = n := by
  induction h with
  | zero r =>
    intro n k
    cases k with
    | zero => rfl
    | suc r' _ => cases r.unique r' rfl rfl
  | suc r _ ih =>
    intro n k
    cases k with
    | zero r' => cases r.unique r' rfl rfl
    | suc r' k => cases r.unique r' rfl rfl; rw [ih k]

theorem numbers_count (h : Numbers False s t) : ∃ n, Counts s n ∧ Counts t n := by
  induction h with
  | zero r r' => exact ⟨0, .zero r, .zero r'⟩
  | suc r r' _ ih => obtain ⟨n, h, k⟩ := ih; exact ⟨n + 1, .suc r h, .suc r' k⟩
  | stuck h => exact h.1.elim

/-- Closed numbers that are equal compute to the same number. -/
theorem equal_numbers (d : Equal [] s t nat) : ∃ n, Counts s n ∧ Counts t n :=
  numbers_count (el_nat (Q := False) ▸ (closed d).el)

/-- Every closed number computes to exactly one number. -/
theorem canonical (d : Typed [] t nat) : ∃ n, Counts t n ∧ ∀ m, Counts t m → m = n := by
  obtain ⟨n, h, _⟩ := equal_numbers d
  exact ⟨n, h, fun _ k => k.unique h⟩

theorem zero_is_not_one : ¬ Equal [] zero (suc zero) nat := by
  intro d
  obtain ⟨n, h, k⟩ := equal_numbers d
  cases (Counts.zero .refl).unique h
  cases k with
  | zero r => cases r with | head e _ => cases e

/-- No closed term is an element of all types. -/
theorem consistent (l : Nat) : ¬ Typed [] t (pi (univ l) (var 0)) := by
  intro d
  have h := closed d
  have e : Uni False l (var 0) (var 0) := uni_iff.2 ⟨_, .stuck (s := var 0) .refl trivial, .stuck (s := var 0) .refl trivial⟩
  have k : El False (var 0) _ _ := el_app h.type h.el (el_univ (Q := False) ▸ e)
  rw [(Means.stuck (n := 0) (s := var 0) .refl trivial).el] at k
  exact k.1

/- Open terms, for which stuck terms count as elements -/

theorem filled (f : Formed g) : ∀ k, Filled True g (dim, fun n => var (n + k)) (dim, fun n => var (n + k)) := by
  induction f with
  | nil => exact fun k => ⟨fun _ => .rfl, fun h => nomatch h⟩
  | @cons g a l _ d ih =>
    intro k
    have w := ih (k + 1)
    have e (b : Term) : b.weaken.subst dim (fun n => var (n + k)) = b.subst dim fun n => var (n + (k + 1)) := by
      simp only [weaken, subst_rename, placed, Nat.add_right_comm, Nat.add_assoc]
    refine ⟨fun _ => .rfl, fun h => ?_⟩
    cases h with
    | newest =>
      have t : IsType True _ := ⟨_, _, (uni_means.1 (meant d w).uni).1⟩
      simp only [by', e]
      exact ⟨t, t, rfl, t.good.stuck trivial trivial trivial⟩
    | @older _ b _ n h =>
      have := w.terms h
      simp only [by', e]
      simpa only [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1] using this

theorem opened (f : Formed g) (d : Equal g s t a) : Member True a a s t := by
  have h := meant (Q := True) d (filled f 0)
  simpa only [by', Nat.add_zero, show (fun n => var n) = var from rfl, subst_var] using h

/-- The computation of the outermost form of a term with a type ends, also below binders. -/
theorem settles (f : Formed g) (d : Typed g t a) : Settles t := (opened f d).type.good.settles (opened f d).el

end Core
