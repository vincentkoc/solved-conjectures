import Mathlib

/-! # Choosing a finite block at a prescribed exponential density -/

open scoped Pointwise

open Filter Topology
namespace Green51ExponentialDensityRate
open scoped Classical

noncomputable def block_slope (n : ℕ) := Real.log n/n

theorem block_slope_zero : Tendsto block_slope atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem select_block {M : ℕ} (large : 2≤M) (loglarge : 1≤Real.log M) {h : ℝ}
    (pos : 0<h) (small : h<block_slope M) :
    ∃ m : ℕ,M< m ∧ 1≤Real.log m ∧ Real.log m≤h*m ∧ h*m≤2*Real.log m ∧ Real.log (1/h)≤Real.log m := by
  have ex : ∃ n : ℕ,M≤n ∧ block_slope n≤h := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_order.mp block_slope_zero).2 h pos)
    exact ⟨max M k,le_max_left ..,(hk _ (le_max_right ..)).le⟩
  let m := Nat.find ex
  have here : M≤ m ∧ block_slope m≤h := Nat.find_spec ex
  have strict : M< m := lt_of_le_of_ne here.1 (by intro eqn;rw [←eqn] at here;exact small.not_ge here.2)
  let j := m-1
  have earlier : ¬(M≤j ∧ block_slope j≤h) := Nat.find_min ex (by change m-1< m;omega)
  have prior : h<block_slope j := lt_of_not_ge (fun contra => earlier ⟨by dsimp [j];omega,contra⟩)
  have jpos : (0:ℝ)<j := by exact_mod_cast (by dsimp [j];omega : 0<j)
  have mpos : (0:ℝ)< m := by exact_mod_cast (by omega : 0< m)
  have prev := (lt_div_iff₀ jpos).mp prior
  have top := (div_le_iff₀ mpos).mp here.2
  have jm : Real.log j≤Real.log m := Real.log_le_log jpos (by exact_mod_cast Nat.sub_le m 1)
  have wm : (m:ℝ)≤2*j := by exact_mod_cast (by dsimp [j];omega : m≤2*j)
  have one : 1≤Real.log m := loglarge.trans (Real.log_le_log (by exact_mod_cast (by omega : 0<M)) (by exact_mod_cast here.1))
  have hi : h*m≤2*Real.log m := by nlinarith only [prev,jm,mul_le_mul_of_nonneg_left wm pos.le]
  have inverse : 1/h≤ m := (div_le_iff₀ pos).mpr (by linarith only [one,top,mul_comm h (m:ℝ)])
  exact ⟨m,strict,one,top,hi,Real.log_le_log (by positivity) inverse⟩

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.block_slope
#print axioms Green51ExponentialDensityRate.block_slope_zero
#print axioms Green51ExponentialDensityRate.select_block
