import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field

/-! # Normalizing logarithmic counts with a vanishing seed cost -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Real Filter
open scoped Topology

theorem log_sandwich (a loss L x cost : ℕ→ℝ) (C : ℝ)
    (apos : ∀ᶠ n in atTop, 0 < a n) (grow : Tendsto L atTop atTop)
    (cheap : Tendsto (fun n => loss n/a n) atTop (𝓝 0))
    (over : Tendsto (fun n => cost n/a n) atTop (𝓝 0))
    (bounds : ∀ᶠ n in atTop, (a n-loss n)*(L n-C)≤ x n ∧ x n≤ cost n+a n*(L n+C)) :
    Tendsto (fun n => x n/(a n*L n)) atTop (𝓝 1) := by
  have inv := tendsto_inv_atTop_zero.comp grow
  have csmall : Tendsto (fun n => C*(L n)⁻¹) atTop (𝓝 0) := by simpa using inv.const_mul C
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have low : Tendsto (fun n => (1-loss n/a n)*(1-C*(L n)⁻¹)) atTop (𝓝 1) := by
    simpa using (one.sub cheap).mul (one.sub csmall)
  have high : Tendsto (fun n => (cost n/a n)*(L n)⁻¹+(1+C*(L n)⁻¹)) atTop (𝓝 1) := by
    simpa using (over.mul inv).add (one.add csmall)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [bounds,apos,grow.eventually_gt_atTop 0] with n h ap lp
    have eq : (1-loss n/a n)*(1-C*(L n)⁻¹)=((a n-loss n)*(L n-C))/(a n*L n) := by
      field_simp <;> ring
    rw [eq]
    exact div_le_div_of_nonneg_right h.1 (by positivity)
  · filter_upwards [bounds,apos,grow.eventually_gt_atTop 0] with n h ap lp
    have eq : (cost n/a n)*(L n)⁻¹+(1+C*(L n)⁻¹)=(cost n+a n*(L n+C))/(a n*L n) := by
      field_simp <;> ring
    rw [eq]
    exact div_le_div_of_nonneg_right h.2 (by positivity)

theorem natural_seed_rate {s m d : ℕ→ℕ} (small : ∀ᶠ n in atTop, (s n)^2≤576*m n)
    (cheap : Tendsto (fun n => Real.sqrt (m n)/d n) atTop (𝓝 0)) :
    Tendsto (fun n => (s n:ℝ)/d n) atTop (𝓝 0) := by
  have hi := cheap.const_mul 24
  simp only [mul_zero] at hi
  apply squeeze_zero' _ _ hi
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [small] with n h
    have cast : (s n:ℝ)^2≤576*(m n:ℝ) := by exact_mod_cast h
    have sq := Real.sq_sqrt (Nat.cast_nonneg (m n) : 0≤(m n:ℝ))
    have floor := Real.sqrt_nonneg (m n:ℝ)
    have e : (s n:ℝ)≤24*Real.sqrt (m n:ℝ) := by
      by_contra! neg
      nlinarith [sq_lt_sq' (by linarith : -(s n:ℝ)<24*Real.sqrt (m n:ℝ)) neg]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right e (Nat.cast_nonneg _ : (0:ℝ)≤ d n)

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.log_sandwich
#print axioms Green51SparseRootEntropy.natural_seed_rate
