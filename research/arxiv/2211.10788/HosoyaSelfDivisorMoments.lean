import HosoyaSelfDivisorLogCounts
import Mathlib.Analysis.PSeries

/-! Reciprocal sums with every fixed logarithmic weight converge over all self-dividing indices. -/
namespace Arxiv.«2211.10788».SelfDivisorCounts
open Finset Real Filter
open scoped Topology
noncomputable section

def moment (a n : ℕ) : ℝ := if n∣lucasFibonacciSum n then (log ((n:ℝ)+1))^a/n else 0

private theorem moment_nonneg (a n : ℕ) : 0 ≤ moment a n := by
  unfold moment
  split_ifs
  · exact div_nonneg (pow_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) ≤ n+1)) _) (by positivity)
  · rfl

private def shell (a j : ℕ) : ℝ := ∑ n∈Ico (2^j) (2^(j+1)),moment a n

private theorem shell_estimate (a j : ℕ) :
    shell a j ≤ ((selfIndices (2^(j+1))).card:ℝ)*((j+1:ℝ)^a/2^j) := by
  let S := (Ico (2^j) (2^(j+1))).filter fun n => n∣lucasFibonacciSum n
  have sub : S ⊆ selfIndices (2^(j+1)) := by
    intro n hn
    obtain ⟨h,div⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(by positivity : 0<2^j).trans_le lo,hi.le⟩,div⟩
  have eq : shell a j=∑ n∈S,(log ((n:ℝ)+1))^a/n := by
    simp [shell,moment,S,sum_filter]
  rw [eq]
  calc
    _ ≤ ∑ _n∈S, ((j+1:ℝ)^a/2^j) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hn).1
      have high : (n:ℝ)+1 ≤ (2:ℝ)^(j+1) := by exact_mod_cast hi
      have h := Real.log_le_log (by positivity) high
      rw [Real.log_pow] at h
      push_cast at h
      have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      have bound : log ((n:ℝ)+1) ≤ j+1 := by nlinarith only [h,mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (show 0≤1-log 2 by linarith)]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])) bound _)
        (by positivity) (by exact_mod_cast lo)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

private theorem summable_shell (a : ℕ) : Summable (shell a) := by
  have base : Summable (fun j : ℕ => 1/(j:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have shift := (summable_nat_add_iff 1).mpr base
  have major : Summable (fun j : ℕ => 16*(1/((j:ℝ)+1)^2)) := by simpa using shift.mul_left (16:ℝ)
  apply Summable.of_norm_bounded_eventually_nat major
  filter_upwards [count_dyadic_log_power (a+2)] with j bound
  have nonneg : 0 ≤ shell a j := sum_nonneg (fun n _ => moment_nonneg a n)
  rw [Real.norm_of_nonneg nonneg]
  apply (shell_estimate a j).trans
  apply (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ ((j:ℝ)+1)^a/2^j)).trans_eq
  rw [pow_add]; field_simp

theorem summable_self_log_moment (a : ℕ) : Summable (moment a) := by
  have total := summable_shell a
  apply summable_of_sum_le (c:=∑' j,shell a j) (moment_nonneg a)
  intro S
  let J := S.image Nat.log2
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=J) (g:=Nat.log2) (fun n hn => mem_image_of_mem _ hn)]
  apply (sum_le_sum (g:=shell a) (fun j _ => ?_)).trans (total.sum_le_tsum J (fun i _ => sum_nonneg (fun n _ => moment_nonneg a n)))
  let A := S.filter fun n => n.log2=j
  have zero : moment a 0=0 := by simp [moment]
  have eq : ∑ n∈A,moment a n=∑ n∈A.erase 0,moment a n := by
    by_cases mem : 0∈A
    · rw [←sum_erase_add _ _ mem,zero,add_zero]
    · rw [erase_eq_of_notMem mem]
  change ∑ n∈A,moment a n ≤ shell a j
  rw [eq]
  apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => moment_nonneg a n)
  intro n hn
  obtain ⟨nz,mem⟩ := mem_erase.mp hn
  rw [←(mem_filter.mp mem).2]
  apply mem_Ico.mpr
  exact ⟨Nat.log2_self_le nz,by simpa only [Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) n⟩

theorem summable_self_reciprocals :
    Summable (fun n : ℕ => if n∣lucasFibonacciSum n then (n:ℝ)⁻¹ else 0) := by
  have h := summable_self_log_moment 0
  change Summable (fun n => moment 0 n) at h
  simpa only [moment,pow_zero,one_div] using h

#print axioms summable_self_log_moment
#print axioms summable_self_reciprocals
end
end Arxiv.«2211.10788».SelfDivisorCounts
