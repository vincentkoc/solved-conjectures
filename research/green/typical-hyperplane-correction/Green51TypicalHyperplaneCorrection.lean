import Green51DimensionCesaroTransfer
import Green51DimensionCorrectionBands

/-! # The logarithmic correction converges to two in natural density -/

open scoped Pointwise

open Finset Filter Green51CircuitQuantization
open scoped Classical Topology
namespace Green51CorrectionDistribution

theorem block_limit : Tendsto (fun d : ℕ => (∑ n ∈ Ico (2^d) (2*2^d),|secondary n-2|)/(2:ℝ)^d)
    atTop (𝓝 0) := by
  have zero : Tendsto (fun d : ℕ => (724:ℝ)/d) atTop (𝓝 0) := by
    simpa only [mul_div_assoc',mul_one,mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 724
  apply squeeze_zero' (.of_forall fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) _ zero
  filter_upwards [eventually_ge_atTop 16] with d hd
  have u := dyadic_secondary hd
  apply (div_le_iff₀ (by positivity : (0:ℝ)< 2^d)).2
  calc
    _ ≤ 724*(2:ℝ)^d/d := u
    _ = _ := by ring

theorem mean_absolute_limit :
    Tendsto (fun X : ℕ => (∑ n ∈ range X,|secondary n-2|)/(X:ℝ)) atTop (𝓝 0) :=
  dyadic_cesaro (fun _ => abs_nonneg _) block_limit

noncomputable def exceptional_dimensions (ε : ℝ) (X : ℕ) :=
  (range X).filter fun n => ε≤|secondary n-2|

theorem natural_density (ε : ℝ) (ep : 0<ε) :
    Tendsto (fun X : ℕ => ((exceptional_dimensions ε X).card:ℝ)/X) atTop (𝓝 0) := by
  have top := mean_absolute_limit.div_const ε
  rw [zero_div] at top
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ top
  filter_upwards [eventually_ge_atTop 1] with X hx
  have ex (n : ℕ) (hn : n∈exceptional_dimensions ε X) : ε≤|secondary n-2| := (mem_filter.mp hn).2
  have one := sum_le_sum ex
  have two := sum_le_sum_of_subset_of_nonneg (s:=exceptional_dimensions ε X) (t:=range X)
    (filter_subset _ _) (fun i _ _ => abs_nonneg (secondary i-2))
  rw [sum_const,nsmul_eq_mul] at one
  have p : 0< (X:ℝ) := by exact_mod_cast (show 0< X by omega)
  apply (le_div_iff₀ ep).2
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (one.trans two) p.le

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.block_limit
#print axioms Green51CorrectionDistribution.mean_absolute_limit
#print axioms Green51CorrectionDistribution.exceptional_dimensions
#print axioms Green51CorrectionDistribution.natural_density
