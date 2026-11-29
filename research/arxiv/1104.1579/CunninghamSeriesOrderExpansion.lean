import CunninghamSeriesFiniteExpansion

/-! A second-order expansion for the common Cunningham singular series. -/
namespace CunninghamChain.SeriesDeficit
open Filter Real
open scoped Topology

private theorem counting_ratio : Tendsto (fun n : ℕ => (n.primeCounting:ℝ)/n) atTop (𝓝 0) := by
  have hu := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have hl := (tendsto_const_nhds (x:=log 4+1)).div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hl
  filter_upwards [hu,eventually_gt_atTop 1] with n h large
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [div_le_iff₀ hn]
  simpa only [Function.comp_apply,Nat.floor_natCast,mul_div_assoc,div_mul_eq_mul_div,
    mul_comm,mul_left_comm,mul_assoc] using h

theorem scaled_count {L : ℕ} (hL : 0<L) :
    Tendsto (fun k : ℕ => ((L*k).primeCounting:ℝ)/k) atTop (𝓝 0) := by
  have large : Tendsto (fun k : ℕ => L*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hL) tendsto_id
  have h := (counting_ratio.comp large).mul_const (L:ℝ)
  rw [zero_mul] at h
  apply h.congr
  intro k
  change ((L*k).primeCounting:ℝ)/(↑(L*k):ℝ)*L=_
  push_cast
  field_simp

noncomputable def scaledError (k : ℕ) : ℝ := (log (chainConstant k)-center k)/k

private theorem bound_limit {L : ℕ} (hL : 2≤L) :
    Tendsto (fun k : ℕ => (blockBound L k+(k:ℝ)*log 2/log k)/k) atTop (𝓝 (4/(L:ℝ))) := by
  have h₂ := scaled_count (L:=2) (by decide)
  have hL' := scaled_count (L:=L) (by omega)
  have hs := (Real.continuous_sqrt.tendsto 0).comp h₂
  have hl := (tendsto_const_nhds (x:=log 2)).div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have v := ((((h₂.const_mul (log 2+3)).add (hs.const_mul (6*Real.sqrt 2))).add
    (hL'.const_mul 4)).add_const (4/(L:ℝ))).add hl
  simp only [Real.sqrt_zero,mul_zero,zero_add,add_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  change (log 2+3)*(_/k)+(6*Real.sqrt 2)*Real.sqrt (_/k)+4*(_/k)+4/(L:ℝ)+log 2/log k=_
  rw [Real.sqrt_div (by positivity),blockBound,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have sp := Real.sqrt_pos.mpr kp
  have factor : Real.sqrt ((2*k).primeCounting:ℝ)/Real.sqrt k =
      Real.sqrt k*Real.sqrt ((2*k).primeCounting:ℝ)/k := by
    apply (div_eq_div_iff sp.ne' kp.ne').mpr
    nlinarith only [show Real.sqrt ((2*k).primeCounting:ℝ)*(Real.sqrt k)^2=
      Real.sqrt ((2*k).primeCounting:ℝ)*k by rw [Real.sq_sqrt kp.le]]
  rw [factor]
  field_simp

/-- Relative to the explicit prime-order terms, the remaining logarithm is o(k). -/
theorem order_expansion : Tendsto scaledError atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨L,lo⟩ := exists_nat_gt (max 2 (8/ε))
  have hL : 2≤L := by exact_mod_cast ((le_max_left ..).trans lo.le : (2:ℝ)≤L)
  have lp : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have close : 4/(L:ℝ)<ε := (div_lt_iff₀ lp).mpr (by
    have b := (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right ..) lo)
    linarith)
  have small := (bound_limit hL).eventually_lt (tendsto_const_nhds (x:=ε)) close
  filter_upwards [small,eventually_ge_atTop 2] with k hs hk
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  rw [Real.dist_eq,sub_zero,scaledError,abs_div,abs_of_pos kp]
  exact (div_le_div_of_nonneg_right (uniform_expansion hk hL) kp.le).trans_lt hs

/-- Centering by the local Euler sum separates the primitive-root prime weight
and the finite positive order deficit in (k,k²]. -/
theorem explicit_order_expansion :
    Tendsto (fun k : ℕ => log (chainConstant k)/k-eulerMass k+primitiveTheta k/k-deficit k/k)
      atTop (𝓝 0) := by
  apply order_expansion.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  unfold scaledError center
  field_simp
  ring

#print axioms order_expansion
#print axioms explicit_order_expansion
end CunninghamChain.SeriesDeficit
