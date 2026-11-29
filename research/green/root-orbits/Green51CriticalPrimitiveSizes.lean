import Green51CriticalAffineSumsets

/-! # Sparse size inequalities throughout the fixed-cardinality Poisson window -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Green51PoissonRows Green51HyperplaneAsymptotic Filter Real
open scoped Topology

theorem critical_sizes (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, 336≤k n ∧ 2*k n≤volume n ∧ 8*(k n)^3≤(volume n)^2 := by
  have vol := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp volume_grows
  have rise := center.add_atTop (Real.tendsto_log_atTop.comp vol)
  have grow : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))) atTop atTop := by simpa using rise
  have model : Tendsto (fun n => (volume n:ℝ)*(inclusionRate k n)^2/2-Real.log (volume n)) atTop (𝓝 t) := by
    apply center.congr
    intro n
    have hp : 0<(volume n:ℝ) := by exact_mod_cast Fintype.card_pos
    dsimp [inclusionRate]
    field_simp <;> ring
  have positive : ∀ᶠ n in atTop, 0 ≤ inclusionRate k n := Eventually.of_forall fun n => by unfold inclusionRate; positivity
  obtain ⟨_,cub,small⟩ := critical_parameters _ _ vol positive model
  filter_upwards [grow.eventually_gt_atTop 336,critical_size_valid k center,
    small.eventually_lt_const (by norm_num : (0:ℝ)<1/2),cub.eventually_lt_const (by norm_num : (0:ℝ)<1/8)] with n big valid thin tiny
  have vh : 0<(volume n:ℝ) := by exact_mod_cast Fintype.card_pos
  have side : (k n:ℝ)≤(volume n:ℝ) := by exact_mod_cast valid.2
  have kpos : 0≤(k n:ℝ) := Nat.cast_nonneg _
  have kbig : (336:ℝ)<k n := big.trans_le ((div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_left side kpos]))
  have sh := (div_lt_iff₀ vh).mp thin
  have sq := tiny
  change (volume n:ℝ)*((k n:ℝ)/(volume n:ℝ))^3<1/8 at sq
  field_simp at sq
  refine ⟨by exact_mod_cast kbig.le,?_,?_⟩
  · exact_mod_cast (show (2:ℝ)*k n≤volume n by linarith)
  · have h : (8:ℝ)*(k n:ℝ)^3≤(volume n:ℝ)^2 := by
      by_contra! neg
      have q := mul_lt_mul_of_pos_left neg vh
      nlinarith
    exact_mod_cast h

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.critical_sizes
