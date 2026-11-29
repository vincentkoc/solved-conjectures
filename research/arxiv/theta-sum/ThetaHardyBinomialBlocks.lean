import ThetaHardyBinomialWeights

/-! Block costs of kth-order Mellin extrapolation gain a factor dᵏ. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardyBinomialBlocks
open ThetaHardyBinomialWeights ThetaHardyEndpointBlocks ThetaHardyEndpointDenominators
open ThetaHardyHyperbolicEndpoint ThetaHardyEndpointRows

def tails (k : ℕ) (d : ℝ) (a b : ℕ) : H := ∑ n∈Ico a b,step k d n • (cutoff n-endpoint)

lemma telescopes (k : ℕ) (d : ℝ) {a b : ℕ} (h : a≤b) :
    ∑ n∈Ico a b,step k d n=weight k d a-weight k d b := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b h ih => rw [sum_Ico_succ_top h,ih,step];ring

lemma cost (k : ℕ) {d : ℝ} (hd : 0≤d) (i : ℕ) :
    ∑ n∈Ico (level i) (level (i+1)),step k d n≤(d*log radix)^k*((i:ℝ)+1)^k := by
  rw [telescopes k d (level_mono i)]
  have L := log_bound d (level_pos (i+1))
  have pos := loss_bounds hd (level_pos (i+1))
  have lo := pow_nonneg (loss_bounds hd (level_pos i)).1 k
  have eq : log (level (i+1):ℝ)=((i:ℝ)+1)*log radix := by
    simp [level,Real.log_pow]
  rw [eq] at L
  have b := pow_le_pow_left₀ pos.1 L k
  rw [show d*((i+1:ℝ)*log radix)=(d*log radix)*(i+1) by ring,mul_pow] at b
  unfold weight
  linarith only [b,lo]

lemma bound {D d : ℝ} (hD : 0≤D) (hd : 0≤d)
    (h : ∀ i n : ℕ,level i≤n → ‖cutoff n-endpoint‖≤D*(1/2:ℝ)^i) (k i : ℕ) :
    ‖tails k d (level i) (level (i+1))‖≤(D*(d*log radix)^k)*(((i:ℝ)+1)^k*(1/2:ℝ)^i) := by
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ n∈Ico (level i) (level (i+1)),step k d n*(D*(1/2:ℝ)^i) := by
         apply sum_le_sum
         intro n hn
         have l := (mem_Ico.mp hn).1
         have ge := step_nonneg hd ((level_pos i).trans_le l) k
         rw [norm_smul,Real.norm_of_nonneg ge]
         exact mul_le_mul_of_nonneg_left (h i n l) ge
       _ ≤ _ := by
         rw [←sum_mul]
         exact (mul_le_mul_of_nonneg_right (cost k hd i) (mul_nonneg hD (by positivity))).trans_eq (by ring)

#print axioms cost
#print axioms bound
end Arxiv.«2501.03234».ThetaHardyBinomialBlocks
