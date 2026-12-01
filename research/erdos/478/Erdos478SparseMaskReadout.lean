import Erdos478ThinningExtrapolationKernel
import Erdos478CompressionCoefficientNorm

/-! The observed score at frequency h depends only on h, the retention
probability, and the chosen polynomial. One index changes it by a bounded amount. -/
namespace Erdos478.ThinnedImages
open Finset Polynomial

theorem coefficient_mass {p q : ℝ[X]} (dom : dominates p q) :
    ∑ j∈p.support,|p.coeff j|≤q.eval 1 := by
  have sub : p.support⊆q.support := by
    intro i hi
    exact mem_support_iff.mpr (ne_of_gt ((abs_pos.mpr (mem_support_iff.mp hi)).trans_le (dom i)))
  calc
    _ ≤ ∑ j∈p.support,q.coeff j := sum_le_sum fun j _ ↦ dom j
    _ ≤ ∑ j∈q.support,q.coeff j := sum_le_sum_of_subset_of_nonneg sub fun j _ _ ↦ (abs_nonneg _).trans (dom j)
    _ = _ := by simp [eval_eq_sum,sum_def]

theorem cutoff_mass (k m : ℕ) :
    ∑ j∈(cutoff k m).support,|(cutoff k m).coeff j|≤3^(2*k*m) := by
  obtain ⟨q,dom,bound⟩ := chebyshev_majorant (2*k)
  have small : |(2*(k:ℝ)+1)⁻¹|≤1 := by rw [abs_of_pos (by positivity),inv_le_one₀ (by positivity)];linarith [show (0:ℝ)≤k by positivity]
  have cmp : dominates (cutoff k m) (q^m) := by
    simpa only [cutoff,map_one,one_mul] using dominates_pow (dominates_mul (dominates_C small) dom) m
  apply (coefficient_mass cmp).trans
  rw [eval_pow,pow_mul]
  exact pow_le_pow_left₀ ((Finset.sum_nonneg fun i _ ↦ abs_nonneg _).trans (coefficient_mass dom)) bound m

noncomputable def escapeBase (q s : ℝ) (j : ℕ) : ℝ := 1-(1-q^j)/s

theorem lost_power {q : ℝ} (lo : 0≤q) (hi : q≤1) (j : ℕ) : 1-q^j≤j*(1-q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have nz := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n:=j) lo hi)) (sub_nonneg.mpr hi)
    rw [pow_succ,Nat.cast_succ]
    nlinarith

theorem base_range {q s : ℝ} (q0 : 0≤q) (q1 : q≤1) (s0 : 0<s) {j : ℕ} (enough : j*(1-q)≤s) :
    0≤escapeBase q s j ∧ escapeBase q s j≤1 := by
  constructor
  · exact sub_nonneg.mpr ((div_le_one s0).mpr ((lost_power q0 q1 j).trans enough))
  · exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (pow_le_one₀ q0 q1 (n:=j))) s0.le)

noncomputable def score (P : ℝ[X]) (q s : ℝ) (h : ℕ) : ℝ :=
  1-∑ j∈P.support,P.coeff j*(escapeBase q s j)^h

theorem score_zero {P : ℝ[X]} (one : P.eval 1=1) (q s : ℝ) : score P q s 0=0 := by
  simpa [score,eval_eq_sum,sum_def] using sub_eq_zero.mpr one.symm

theorem score_step (P : ℝ[X]) (q s : ℝ) (h : ℕ) (range : ∀ j∈P.support,0≤escapeBase q s j ∧ escapeBase q s j≤1) :
    |score P q s (h+1)-score P q s h|≤∑ j∈P.support,|P.coeff j| := by
  simp only [score,sub_sub_sub_cancel_left,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
  rw [←mul_sub,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  obtain ⟨a,b⟩ := range j hj
  have h1 := pow_le_one₀ a b (n:=h)
  have h2 := pow_le_one₀ a b (n:=h+1)
  exact abs_le.mpr ⟨by linarith [pow_nonneg a h],by linarith [pow_nonneg a (h+1)]⟩

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.coefficient_mass
#print axioms Erdos478.ThinnedImages.cutoff_mass
#print axioms Erdos478.ThinnedImages.escapeBase
#print axioms Erdos478.ThinnedImages.lost_power
#print axioms Erdos478.ThinnedImages.base_range
#print axioms Erdos478.ThinnedImages.score
#print axioms Erdos478.ThinnedImages.score_zero
#print axioms Erdos478.ThinnedImages.score_step
