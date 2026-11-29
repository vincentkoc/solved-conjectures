import Green33CriticalDirectionMenus

/-! The number of available directions and partitions must leave every
bounded range if their rectangles cover density one at the Green size. -/
open Finset Filter
open scoped Topology
namespace Green33IntervalMenus

theorem menuBudget_mono : Monotone menuBudget := by
  intro r s h
  apply max_le_max_left
  exact (Nat.pow_le_pow_left (by omega : r+1≤ s+1) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 6257 h))

theorem linear_direction_cost {N r : ℕ} [NeZero N] {C : Fin r → Type*} [∀ i,DecidableEq (C i)]
    (A : Finset (ZMod N)) (u : Fin r → (ZMod N)ˣ) (f : (i : Fin r) → ZMod N → C i)
    (B h : ℕ) (size : A.card^2≤2*N+B*A.card) (holes : N≤(unitOutputs A u f).card+h*A.card) :
    A.card ≤ menuBudget r*(B+2*h) := by
  rcases Nat.eq_zero_or_pos A.card with zero|pos
  · rw [zero]; exact Nat.zero_le _
  have cost := unit_direction_error A u f _ _ size holes
  apply Nat.le_of_mul_le_mul_right (show A.card*A.card≤(menuBudget r*(B+2*h))*A.card from ?_) pos
  nlinarith only [cost]

theorem directions_tend_to_infinity {α : Type*} {l : Filter α}
    (N : α → ℕ+) (r : α → ℕ) {C : (t : α) → Fin (r t) → Type*} [∀ t i,DecidableEq (C t i)]
    (A : (t : α) → Finset (ZMod (N t))) (u : (t : α) → Fin (r t) → (ZMod (N t))ˣ)
    (f : (t : α) → (i : Fin (r t)) → ZMod (N t) → C t i)
    (critical : Tendsto (fun t => ((A t).card:ℝ)/Real.sqrt (N t)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun t => ((unitOutputs (A t) (u t) (f t)).card:ℝ)/(N t)) l (𝓝 1)) :
    Tendsto r l atTop := by
  apply tendsto_atTop.mpr
  intro m
  let D : ℝ := menuBudget m
  have three : 3≤ menuBudget m := Nat.le_max_left ..
  have pos : 0<D := by dsimp [D]; exact_mod_cast (by omega : 0< menuBudget m)
  let ε := 1/(3*D)
  have ep : 0<ε := by dsimp [ε]; positivity
  have a := (Metric.tendsto_nhds.mp critical) (min 1 (ε/4)) (by positivity)
  have b := (Metric.tendsto_nhds.mp dense) ε ep
  filter_upwards [a,b] with t near almost
  by_contra! small
  have cap := critical_menu_density (N t) (A t) (u t) (f t) ep (by simpa [Real.dist_eq] using near)
  have low := (abs_lt.mp (show |((unitOutputs (A t) (u t) (f t)).card:ℝ)/(N t)-1|<ε by
    simpa [Real.dist_eq] using almost)).1
  have ord : (menuBudget (r t):ℝ) ≤ D := by dsimp [D]; exact_mod_cast menuBudget_mono small.le
  have z : 3≤ menuBudget (r t) := Nat.le_max_left ..
  have pos' : 0<(menuBudget (r t):ℝ) := by exact_mod_cast (show 0< menuBudget (r t) by omega)
  have inv := one_div_le_one_div_of_le pos' ord
  have eq : 3*ε=1/D := by dsimp [ε]; field_simp
  linarith

#print axioms linear_direction_cost
#print axioms directions_tend_to_infinity
end Green33IntervalMenus
