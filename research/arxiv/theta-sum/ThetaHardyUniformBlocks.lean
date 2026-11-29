import ThetaHardyRawExtrapolation
import ThetaHardyUniformLoss

/-! Summation over geometric product blocks transfers every fixed order of the loss bound to a uniform predictor estimate. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyUniformBlocks
open ThetaHardyProductIncrements ThetaHardyBinomialWeights ThetaHardyEndpointBlocks ThetaHardyUniformLoss
open ThetaHardyDegreeSpacing ThetaHardyRawExtrapolation ThetaProfiniteUnits

def ratio (b : ℝ) := (radix:ℝ)^(-b)
def shell (b : ℝ) (r i : ℕ) := ((i:ℝ)+1)^r*ratio b^i
def coeff (r : ℕ) := 4*factor r*log radix

lemma log_radix : 0<log (radix:ℝ) := log_pos (by exact_mod_cast radix_big)
lemma coeff_pos {r : ℕ} (hr : 0<r) : 0<coeff r := by unfold coeff;exact mul_pos (mul_pos (by norm_num) (factor_pos hr)) log_radix
lemma ratio_pos (b : ℝ) : 0<ratio b := rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt radix_big)) _

lemma ratio_lt {b : ℝ} (hb : 0<b) : ratio b<1 :=
  rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast radix_big) (neg_lt_zero.mpr hb)

lemma geom {b : ℝ} (hb : 0<b) (r : ℕ) : Summable (shell b r) := by
  have H := summable_pow_mul_geometric_of_norm_lt_one r (r:=ratio b)
    (by rw [Real.norm_of_nonneg (ratio_pos b).le];exact ratio_lt hb)
  have T := (summable_nat_add_iff 1).mpr H
  apply (T.mul_right (ratio b)⁻¹).congr
  intro j
  simp only [shell,Nat.cast_add,Nat.cast_one,pow_succ,mul_assoc,mul_inv_cancel₀ (ratio_pos b).ne',mul_one]

lemma decay {b : ℝ} (hb : 0<b) {i n : ℕ} (hn : level i≤n) : (n:ℝ)^(-b)≤ratio b^i := by
  apply (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (level_pos i)) (by exact_mod_cast hn) (neg_nonpos.mpr hb.le)).trans_eq
  simp only [level,Nat.cast_pow,ratio,←rpow_pow_comm (Nat.cast_nonneg radix)]

theorem block {r k : ℕ} (hr : 0<r) (hk : r≤k) {d b A : ℝ} (hd : 0<d) (hb : 0<b) (hn : 0≤A)
    {x : G} {y : ℝ} (H : ∀ n : ℕ,0<n → |raw n x-y|≤A*(n:ℝ)^(-b)) (i : ℕ) :
    |segment k d (level i) (level (i+1)) x y|≤A*(coeff r*spacing k d)^r*shell b r i := by
  have J := ThetaHardyRawExtrapolation.block (k:=k) hd (level_pos i) (level_mono i) (x:=x) (y:=y)
    (B:=A*ratio b^i) (fun n h => (H n ((level_pos i).trans_le (mem_Ico.mp h).1)).trans
      (mul_le_mul_of_nonneg_left (decay hb (mem_Ico.mp h).1) hn))
  have L := order hr hk (level_pos (i+1)) hd
  have l : log (level (i+1):ℝ)=((i:ℝ)+1)*log radix := by simp [level,log_pow]
  rw [l] at L
  have s : weight k d (level i)-weight k d (level (i+1))≤loss d (level (i+1))^k := by
    unfold weight
    linarith only [pow_nonneg (loss_bounds hd.le (level_pos i)).1 k]
  apply J.trans ((mul_le_mul_of_nonneg_right (s.trans L) (mul_nonneg hn (pow_nonneg (ratio_pos b).le i))).trans_eq ?_)
  unfold coeff shell
  simp only [mul_pow]
  ring

lemma initial_segment {r k : ℕ} (hr : 0<r) (hk : r≤k) {d b A : ℝ} (hd : 0<d) (hb : 0<b) (hn : 0≤A)
    {x : G} {y : ℝ} (H : ∀ n : ℕ,0<n → |raw n x-y|≤A*(n:ℝ)^(-b)) (j : ℕ) :
    |segment k d 1 (level j) x y|≤A*(coeff r*spacing k d)^r*∑ i∈range j,shell b r i := by
  induction j with
  | zero => simp [ThetaHardyRawExtrapolation.segment,level]
  | succ j ih =>
    rw [show segment k d 1 (level (j+1)) x y=segment k d 1 (level j) x y+
      segment k d (level j) (level (j+1)) x y from (sum_Ico_consecutive _ (level_pos j) (level_mono j)).symm,
      sum_range_succ,mul_add]
    exact (abs_add_le ..).trans (add_le_add ih (block hr hk hd hb hn H j))

#print axioms block
#print axioms initial_segment
end Arxiv.«2501.03234».ThetaHardyUniformBlocks
