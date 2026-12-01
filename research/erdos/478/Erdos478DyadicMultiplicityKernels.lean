import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A polynomial in the dyadic generating-function nodes approximates
the indicator of a single multiplicity, uniformly over all nonnegative counts. -/
namespace Erdos478.MultiplicitySamples
open Finset Polynomial Filter
open scoped Topology

noncomputable def node (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem node_pos (n : ℕ) : 0<node n := pow_pos (by norm_num) n

theorem node_antitone : StrictAnti node := pow_right_strictAnti₀ (by norm_num : 0<(1/2:ℝ)) (by norm_num)

noncomputable def cardinalPoly (j : ℕ) : ℝ[X] := Lagrange.basis (range (j+1)) node j

noncomputable def coefficientMass (P : ℝ[X]) : ℝ := ∑ h∈range (P.natDegree+1),|P.coeff h|

theorem eval_unit_bound (P : ℝ[X]) {x : ℝ} (lo : 0≤x) (hi : x≤1) : |P.eval x|≤coefficientMass P := by
  rw [eval_eq_sum_range]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro h _
  rw [abs_mul,abs_of_nonneg (pow_nonneg lo _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ lo hi)

noncomputable def atomKernel (j M n : ℕ) : ℝ := (node n/node j)^M*(cardinalPoly j).eval (node n)

theorem early_kernel (j M n : ℕ) (hn : n≤j) : atomKernel j M n=if n=j then 1 else 0 := by
  by_cases eq : n=j
  · subst n
    simp only [atomKernel,div_self (node_pos _).ne',one_pow,one_mul,cardinalPoly,if_true]
    exact Lagrange.eval_basis_self node_antitone.injective.injOn (mem_range.mpr (by omega))
  · rw [if_neg eq,atomKernel,cardinalPoly,Lagrange.eval_basis_of_ne (Ne.symm eq) (mem_range.mpr (by omega)),mul_zero]

theorem late_kernel (j M n : ℕ) (hn : j<n) : |atomKernel j M n|≤node M*coefficientMass (cardinalPoly j) := by
  have rle : node n/node j≤1/2 := by
    apply (div_le_iff₀ (node_pos j)).mpr
    have h := node_antitone.antitone (show j+1≤n by omega)
    simpa only [node,pow_succ'] using h
  have le : node n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [atomKernel,abs_mul,abs_of_nonneg (pow_nonneg (div_nonneg (node_pos n).le (node_pos j).le) _)]
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (node_pos n).le (node_pos j).le) rle M)
    (eval_unit_bound _ (node_pos n).le le) (abs_nonneg _) (node_pos M).le

theorem atom_approximation (j : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ M : ℕ,0<M ∧ ∀ n : ℕ,|atomKernel j M n-(if n=j then 1 else 0)|≤ε := by
  have t : Tendsto (fun M ↦ node M*coefficientMass (cardinalPoly j)) atTop (𝓝 0) := by
    simpa only [node,zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_const (coefficientMass (cardinalPoly j))
  obtain ⟨M,hm,err⟩ := ((eventually_gt_atTop 0).and (t.eventually_lt_const ep)).exists
  refine ⟨M,hm,fun n ↦ ?_⟩
  by_cases low : n≤j
  · rw [early_kernel j M n low,sub_self,abs_zero];exact ep.le
  · rw [if_neg (show n≠j by omega),sub_zero]
    exact (late_kernel j M n (by omega)).trans err.le

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.node
#print axioms Erdos478.MultiplicitySamples.node_pos
#print axioms Erdos478.MultiplicitySamples.node_antitone
#print axioms Erdos478.MultiplicitySamples.cardinalPoly
#print axioms Erdos478.MultiplicitySamples.coefficientMass
#print axioms Erdos478.MultiplicitySamples.eval_unit_bound
#print axioms Erdos478.MultiplicitySamples.atomKernel
#print axioms Erdos478.MultiplicitySamples.early_kernel
#print axioms Erdos478.MultiplicitySamples.late_kernel
#print axioms Erdos478.MultiplicitySamples.atom_approximation
