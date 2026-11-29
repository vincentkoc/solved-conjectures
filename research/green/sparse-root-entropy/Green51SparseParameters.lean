import Green51SparseLogSandwich
import Green51SubexponentialRootBudget

/-! # Growth of the support, logarithmic normalization, and cost of the short root fibre -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Filter Real Green51RootScarcity
open scoped Topology

theorem sparse_parameters (m d : ℕ→ℕ) (positive : ∀ n, 0 < m n)
    (above : Tendsto (fun n => (d n:ℝ)/Real.sqrt (m n)) atTop atTop)
    (sparse : Tendsto (fun n => (m n:ℝ)/d n) atTop atTop) :
    Tendsto d atTop atTop ∧ Tendsto (fun n => Real.sqrt (m n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n => Real.log ((m n:ℝ)/d n)) atTop atTop ∧ ∀ᶠ n in atTop, 4*d n≤ m n := by
  have dreal : Tendsto (fun n => (d n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ above
    intro n
    have hm : (1:ℝ)≤ m n := by exact_mod_cast positive n
    have hr : (1:ℝ)≤ Real.sqrt (m n) := by simpa using Real.sqrt_le_sqrt hm
    exact div_le_self (Nat.cast_nonneg _) hr
  have grow : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [dreal.eventually_ge_atTop (b:ℝ)] with n hn
    exact_mod_cast hn
  refine ⟨grow,?_,Real.tendsto_log_atTop.comp sparse,?_⟩
  · simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp above
  · filter_upwards [sparse.eventually_ge_atTop 4,grow.eventually_ge_atTop 1] with n h pos
    have p : (0:ℝ)< d n := by exact_mod_cast pos
    exact_mod_cast (le_div_iff₀ p).mp h

theorem sparse_overhead_rate {d : ℕ→ℕ} (grow : Tendsto d atTop atTop) :
    Tendsto (fun n => Real.log (overhead (4*d n))/(d n:ℝ)) atTop (𝓝 0) := by
  have grow4 : Tendsto (fun n => 4*d n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n, d n≤4*d n) grow
  have h := (overhead_rate.comp grow4).const_mul 4
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [grow.eventually_ge_atTop 1] with n hn
  change 4*(Real.log (overhead (4*d n))/((4*d n:ℕ):ℝ))=_
  push_cast
  ring

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.sparse_parameters
#print axioms Green51SparseRootEntropy.sparse_overhead_rate
