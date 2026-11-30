import Green39ShiftedCouponRates
import Green39CriticalSubgroups

/-! # Finite budgets realizing and bounding the second-order window at every sample size -/

open Real Filter Topology Green39CouponWindowScale Green39CriticalSubgroups Green39ShiftedCouponRates

namespace Green39CouponWindowOrders

noncomputable def budget (c : ℝ) (k : ℕ) : ℕ := ⌊(k:ℝ)*level c k⌋₊
noncomputable def index (c : ℝ) (k : ℕ) : ℕ := blocks k (budget c k)
noncomputable def cell (c : ℝ) (k : ℕ) : ℕ := width k (budget c k)
noncomputable def order (c : ℝ) (k : ℕ) : ℕ := index c k*cell c k

theorem budget_range (c : ℝ) : ∀ᶠ k in atTop, 0<k ∧ k≤budget c k ∧ budget c k≤k^2 := by
  have err : Tendsto (fun k => level c k-level c k) atTop (𝓝 0) := by simp
  have small := (linear_loss err).eventually_le_const zero_lt_one
  filter_upwards [small,(level_top c).eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with k low large kp
  have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hi := (div_le_one kr).mp low
  refine ⟨by omega,Nat.le_floor (by simpa using mul_le_mul_of_nonneg_left large kr.le),?_⟩
  exact_mod_cast (Nat.floor_le (mul_nonneg kr.le (zero_le_one.trans large))).trans
    (show (k:ℝ)*level c k ≤ (k:ℝ)^2 by nlinarith only [mul_le_mul_of_nonneg_left hi kr.le])

theorem rounded (c : ℝ) : Tendsto (fun k => (budget c k:ℝ)/k-level c k) atTop (𝓝 0) := by
  have lim : Tendsto (fun k : ℕ => -(1/(k:ℝ))) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) tendsto_natCast_atTop_atTop).neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds _ _
  · filter_upwards [budget_range c] with k ⟨kp,_,_⟩
    have kr : 0<(k:ℝ) := by exact_mod_cast kp
    have low := Nat.lt_floor_add_one ((k:ℝ)*level c k)
    change -(1/(k:ℝ)) ≤ (budget c k:ℝ)/k-level c k
    apply le_of_mul_le_mul_right _ kr
    rw [neg_mul,div_mul_cancel₀ _ kr.ne',sub_mul,div_mul_cancel₀ _ kr.ne']
    dsimp [budget]
    linarith only [low,mul_comm (level c k) (k:ℝ)]
  · filter_upwards [(level_top c).eventually_ge_atTop 0,eventually_ge_atTop (1:ℕ)] with k large kp
    have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    apply sub_nonpos.mpr
    apply (div_le_iff₀ kr).mpr
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg kr.le large)

theorem cyclic_data (c : ℝ) : ∀ᶠ k in atTop,
    0 < index c k ∧ 0<cell c k ∧ cell c k≤budget c k ∧ k^2≤order c k ∧ (order c k).sqrt=k := by
  filter_upwards [budget_range c] with k ⟨kp,mid,top⟩
  obtain ⟨b,_,m,mc,n,sq⟩ := geometry kp mid
  exact ⟨b,m,mc,n,sq⟩

theorem upper_window (c : ℝ) : Window c (fun k => k^2) (budget c) := by
  refine ⟨(budget_range c).mono (fun k h => ⟨h.1.trans_le h.2.1,le_rfl⟩),?_⟩
  apply (rounded c).congr'
  filter_upwards [budget_range c] with k ⟨kp,_,_⟩
  have kr : (k:ℝ)≠0 := by exact_mod_cast kp.ne'
  dsimp [occupancy]
  push_cast
  field_simp

theorem lower_window (c : ℝ) : Window c (order c) (cell c) := by
  refine ⟨(cyclic_data c).mono (fun k g => ⟨g.2.1,g.2.2.2.1⟩),?_⟩
  let a := fun k : ℕ => (budget c k:ℝ)/k
  have close : Tendsto (fun k : ℕ => a k-(k:ℝ)/index c k) atTop (𝓝 0) := by
    have bounds := (budget_range c).mono (fun k h => ceiling_error h.1 (h.1.trans_le h.2.1))
    exact squeeze_zero' (bounds.mono fun k h => h.1) (bounds.mono fun k h => h.2) (square_loss (rounded c))
  have result := (rounded c).sub close
  simp only [sub_zero] at result
  apply result.congr'
  filter_upwards [cyclic_data c,budget_range c] with k ⟨bp,mp,_,_,_⟩ ⟨kp,_,_⟩
  have kr : (k:ℝ)≠0 := by exact_mod_cast kp.ne'
  have br : (index c k:ℝ)≠0 := by exact_mod_cast bp.ne'
  have mr : (cell c k:ℝ)≠0 := by exact_mod_cast mp.ne'
  dsimp [a,order,occupancy]
  push_cast
  field_simp
  ring

#print axioms upper_window
#print axioms lower_window

end Green39CouponWindowOrders
