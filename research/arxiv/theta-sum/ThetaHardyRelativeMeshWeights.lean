import ThetaHardyUniformMeshEnergy

/-! Reciprocal square weights pay for the dyadic cutoffs above a moving lower scale. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardyRelativeMeshWeights

def weight (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2
def endpoint (j : ℕ) : ℝ := weight j*4^j

lemma nonneg (j : ℕ) : 0≤weight j := by unfold weight;positivity
lemma endpoint_nonneg (j : ℕ) : 0≤endpoint j := mul_nonneg (nonneg _) (by positivity)

lemma cell {j : ℕ} (h : 0<j) : weight j≤1/(j:ℝ)-1/((j:ℝ)+1) := by
  have p : (0:ℝ)<j := Nat.cast_pos.mpr h
  unfold weight
  field_simp
  linarith

theorem tail (J k : ℕ) (pos : 0<J) :
    (∑ j∈Ico J (k+1),weight j)≤1/(J:ℝ) := by
  by_cases sub : J≤k+1
  · have est (n : ℕ) (hn : J≤n) : (∑ j∈Ico J n,weight j)≤1/(J:ℝ)-1/(n:ℝ) := by
      induction n,hn using Nat.le_induction with
      | base => simp
      | succ m h ih =>
        rw [sum_Ico_succ_top h]
        have c := cell (pos.trans_le h)
        push_cast
        linarith
    have h := est _ sub
    linarith only [h,show (0:ℝ)≤1/((k+1:ℕ):ℝ) by positivity]
  · rw [Ico_eq_empty_of_le (le_of_not_ge sub),sum_empty]
    positivity

lemma growth {j : ℕ} (h : 2≤j) : 2*endpoint j≤endpoint (j+1) := by
  have p : (2:ℝ)≤j := by exact_mod_cast h
  have a : 0<(j:ℝ)+1 := by positivity
  have b : 0<(j:ℝ)+1+1 := by positivity
  unfold endpoint weight
  push_cast
  field_simp
  rw [pow_succ (4:ℝ) j]
  have G : 2*(((j:ℝ)+1)+1)^2≤4*((j:ℝ)+1)^2 := by nlinarith only [p,mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) p]
  nlinarith only [mul_le_mul_of_nonneg_right G (pow_nonneg (by norm_num : (0:ℝ)≤4) j)]

theorem envelope (k : ℕ) (h : 2≤k) : (∑ j∈range (k+1),endpoint j)≤4*endpoint k := by
  induction k,h using Nat.le_induction with
  | base => norm_num [sum_range_succ,endpoint,weight]
  | succ k h ih =>
    rw [sum_range_succ]
    linarith only [ih,growth h,endpoint_nonneg (k+1)]

end Arxiv.«2501.03234».ThetaHardyRelativeMeshWeights
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeMeshWeights.tail
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeMeshWeights.envelope
