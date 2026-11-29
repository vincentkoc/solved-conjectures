import Green51TypicalDimensionMeans

/-! # An elementary dyadic criterion for Cesàro convergence -/

open scoped Pointwise

open Finset Filter
open scoped Topology
namespace Green51CorrectionDistribution

theorem dyadic_cesaro {f : ℕ → ℝ} (nonneg : ∀ n, 0≤ f n)
    (block : Tendsto (fun d : ℕ => (∑ n ∈ Ico (2^d) (2*2^d),f n)/(2:ℝ)^d) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (∑ n ∈ range X,f n)/(X:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at block ⊢
  intro ε ep
  obtain ⟨D,hD⟩ := block (ε/4) (by positivity)
  let C := ∑ i ∈ range (2^D),f i
  have boundAt (j : ℕ) (hj : D≤ j) : (∑ n ∈ range (2^j),f n)≤ C+(ε/4)*(2:ℝ)^j := by
    induction j,hj using Nat.le_induction with
    | base =>
      change C≤ C+_
      have : (0:ℝ)≤ (ε/4)*2^D := by positivity
      linarith
    | succ j hj ih =>
      have h := hD j hj
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sum_nonneg fun n _ => nonneg n) (by positivity))] at h
      have u := (div_lt_iff₀ (by positivity : (0:ℝ)< 2^j)).mp h
      have inc : (2:ℕ)^j≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      rw [←sum_range_add_sum_Ico f inc]
      rw [show (2:ℕ)^(j+1)=2*2^j by rw [pow_succ];omega]
      rw [pow_succ]
      linarith only [ih,u]
  obtain ⟨M,hM⟩ := exists_nat_gt (2*C/ε)
  refine ⟨max (2^D) M,?_⟩
  intro X hX
  have xx : 0< X := lt_of_lt_of_le (by positivity : 0<(2:ℕ)^D) ((le_max_left _ _).trans hX)
  have realpos : 0< (X:ℝ) := by exact_mod_cast xx
  have lelog : D≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by decide) xx.ne').2 (by omega)
  let j := Nat.log 2 X+1
  have cover : X≤ 2^j := (Nat.lt_pow_succ_log_self (by decide) X).le
  have small : 2^j≤ 2*X := by
    have lo := Nat.pow_log_le_self (b:=2) xx.ne'
    dsimp [j];rw [pow_succ];omega
  have scaled : (2:ℝ)^j≤ 2*X := by exact_mod_cast small
  have u := boundAt j (by dsimp [j];omega)
  have a : (∑ n ∈ range X,f n)≤∑ n ∈ range (2^j),f n :=
    sum_le_sum_of_subset_of_nonneg (range_mono cover) (fun i _ _ => nonneg i)
  have mx : (M:ℝ)≤ X := by exact_mod_cast (show M≤ X by omega)
  have low := (div_lt_iff₀ ep).1 (hM.trans_le mx)
  have bound := mul_le_mul_of_nonneg_left scaled (show 0≤ε/4 by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sum_nonneg fun n _ => nonneg n) realpos.le)]
  apply (div_lt_iff₀ realpos).2
  linarith only [a,u,low,bound]

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.dyadic_cesaro
