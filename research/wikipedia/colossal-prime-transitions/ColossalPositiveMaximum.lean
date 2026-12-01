import ColossalCommonParameter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Existence of global maximizers over all positive integers at every positive parameter. -/

set_option pp.fullNames true

open Real Finset Filter
open scoped ArithmeticFunction.sigma Topology

namespace ColossallyAbundantNumber.PrimeTransitions

def PositiveMaximum (ε : ℝ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, 0 < k → weight ε k ≤ weight ε m

theorem weight_pos {n : ℕ} (hn : 0 < n) (ε : ℝ) : 0 < weight ε n := by
  unfold weight
  positivity

theorem weight_one (ε : ℝ) : weight ε 1=1 := by simp [weight]

theorem sigma_harmonic {n : ℕ} (hn : 0 < n) : (σ 1 n:ℝ)/(n:ℝ) ≤ 1+log n := by
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  calc
    _ = ∑ d ∈ n.divisors, ((n/d:ℕ):ℝ)/(n:ℝ) := by
      rw [←sum_div,←Nat.cast_sum,ArithmeticFunction.sigma_one_apply]
      exact congrArg (fun k : ℕ => (k:ℝ)/(n:ℝ)) (Nat.sum_div_divisors n (fun x : ℕ => x)).symm
    _ = ∑ d ∈ n.divisors, (d:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro d hd
      have h := (Nat.mem_divisors.mp hd).1
      have dp : 0 < d := Nat.pos_of_mem_divisors hd
      rw [Nat.cast_div h (by exact_mod_cast dp.ne' : (d:ℝ)≠0)]
      field_simp
    _ ≤ ∑ d ∈ Icc 1 n, (d:ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩
      · intros; positivity
    _ = (harmonic n:ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_le_one_add_log n

/-- A witness exists before imposing any tie convention or any condition on prime factors. -/
theorem exists_positive_maximum {ε : ℝ} (hε : 0<ε) : ∃ m, PositiveMaximum ε m := by
  have van : Tendsto (fun x : ℝ => (1+log x)/x^ε) atTop (𝓝 0) := by
    have u := (tendsto_rpow_atTop hε).inv_tendsto_atTop
    have v := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    simpa only [add_div,one_div,add_zero,Pi.inv_apply] using u.add v
  have event : ∀ᶠ n : ℕ in atTop, (1+log (n:ℝ))/(n:ℝ)^ε < 1 :=
    (van.comp tendsto_natCast_atTop_atTop).eventually_lt_const (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp event
  obtain ⟨m,hm,best⟩ := exists_max_image (Icc 1 (N+1)) (weight ε) (nonempty_Icc.mpr (by omega))
  refine ⟨m,(mem_Icc.mp hm).1,?_⟩
  intro k hk
  by_cases within : k≤N+1
  · exact best k (mem_Icc.mpr ⟨hk,within⟩)
  · have kr : (0:ℝ)<k := by exact_mod_cast hk
    have bound : weight ε k ≤ (1+log k)/(k:ℝ)^ε := by
      unfold weight
      rw [Real.rpow_add kr,Real.rpow_one,←div_div]
      exact div_le_div_of_nonneg_right (sigma_harmonic hk) (Real.rpow_nonneg kr.le _)
    have one := best 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    rw [weight_one] at one
    exact (bound.trans (hN k (by omega)).le).trans one

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.sigma_harmonic
#print axioms ColossallyAbundantNumber.PrimeTransitions.exists_positive_maximum
