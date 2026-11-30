import KeithDecimalCount
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Convergence of the reciprocal sum of the original decimal Keith numbers -/

open Finset Real Filter
namespace KeithNumber.DecimalCounts

open scoped Classical in
noncomputable def weight (s : ℝ) (n : ℕ) : ℝ :=
  if IsKeithNumber n then ((n:ℝ)^s)⁻¹ else 0

private theorem weight_nonneg (s : ℝ) (n : ℕ) : 0 ≤ weight s n := by
  unfold weight
  split <;> positivity

private theorem shell_weight {s : ℝ} (hs : 0 ≤ s) (d : ℕ) :
    ∑ n ∈ shell d, weight s n ≤ (shell d).card*((10:ℝ)^s/((10:ℝ)^s)^d) := by
  classical
  have each (n : ℕ) (hn : n ∈ shell d) : weight s n ≤ (10:ℝ)^s/((10:ℝ)^s)^d := by
    obtain ⟨len,keith⟩ := mem_shell.mp hn
    have nz : 0<n := by have := keith.2.1; omega
    have low := Nat.base_pow_length_digits_le 10 n (by decide) nz.ne'
    rw [len] at low
    have lo : (10:ℝ)^d ≤ 10*n := by exact_mod_cast low
    have b := rpow_le_rpow (by positivity) lo hs
    rw [←rpow_natCast_mul (by norm_num : (0:ℝ)≤10),mul_comm (d:ℝ) s,
      rpow_mul_natCast (by norm_num : (0:ℝ)≤10),mul_rpow (by norm_num) (Nat.cast_nonneg n)] at b
    rw [weight,if_pos keith,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact b
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum each

theorem summable_decimal_powers {s : ℝ} (hs : 8 < (10:ℝ)^s) : Summable (weight s) := by
  classical
  have sp : 0 ≤ s := by
    by_contra! neg
    linarith only [rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ)≤10) neg.le,hs]
  let q := 8/(10:ℝ)^s
  have qn : 0 ≤ q := by dsimp [q]; positivity
  have lt : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg qn]
    exact (div_lt_one (by positivity)).mpr hs
  let f := fun d : ℕ ↦ ∑ n ∈ shell d, weight s n
  have nonneg (d : ℕ) : 0 ≤ f d := sum_nonneg fun n _ ↦ weight_nonneg s n
  have total : Summable f := by
    apply Summable.of_norm_bounded_eventually_nat ((summable_pow_mul_geometric_of_norm_lt_one 2 lt).mul_left (1440*(10:ℝ)^s))
    filter_upwards [eventually_ge_atTop (128:ℕ)] with d big
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg d)]
    apply (shell_weight sp d).trans
    have count : ((shell d).card:ℝ) ≤ 1440*(d:ℝ)^2*8^d := by exact_mod_cast shell_count big
    calc
      _ ≤ (1440*(d:ℝ)^2*8^d)*((10:ℝ)^s/((10:ℝ)^s)^d) :=
        mul_le_mul_of_nonneg_right count (by positivity)
      _ = _ := by simp only [q,div_pow]; ring
  apply summable_of_sum_le (c:=∑' d, f d) (weight_nonneg s)
  intro S
  let digits := fun n : ℕ ↦ (Nat.digits 10 n).length
  let J := S.image digits
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=J) (g:=digits) (fun n hn ↦ mem_image_of_mem _ hn)]
  apply (sum_le_sum (g:=f) (fun d _ ↦ ?_)).trans (total.sum_le_tsum J (fun d _ ↦ nonneg d))
  let T := S.filter (fun n ↦ digits n=d)
  have support : ∑ n ∈ T, weight s n = ∑ n ∈ T.filter IsKeithNumber, weight s n := by
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases h : IsKeithNumber n <;> simp [h,weight]
  change (∑ n ∈ T, weight s n) ≤ ∑ n ∈ shell d, weight s n
  rw [support]
  apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ ↦ weight_nonneg s n)
  intro n hn
  obtain ⟨mem,keith⟩ := mem_filter.mp hn
  exact mem_shell.mpr ⟨(mem_filter.mp mem).2,keith⟩

open scoped Classical in
theorem original_reciprocals :
    Summable (fun n : ℕ ↦ if KeithNumber.IsKeithNumber n then (n:ℝ)⁻¹ else 0) := by
  convert summable_decimal_powers (s:=1) (by norm_num) using 1
  funext n
  simp [weight]

end KeithNumber.DecimalCounts

#print axioms KeithNumber.DecimalCounts.summable_decimal_powers
#print axioms KeithNumber.DecimalCounts.original_reciprocals
