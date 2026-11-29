import ThetaHardyLatticeEnvelope
import ThetaHardyLatticeIncrements
import ThetaHardyBinomialCutoffs

/-! Uniform total error in the high-order cutoff is bounded at the original product power-saving exponent. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyLatticeTail
open ThetaHardyLatticeEnvelope ThetaHardyLatticeIncrements ThetaHardyBinomialWeights ThetaHardyBinomialBlocks
open ThetaHardyEndpointRows ThetaHardyHyperbolicEndpoint ThetaHardyEndpointDenominators

def constant (a d : ℝ) := (2:ℝ)^a*(a/d)^(a/d)
lemma constant_pos {a d : ℝ} (ha : 0<a) (hd : 0<d) : 0<constant a d :=
  mul_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (div_pos ha hd) _)

theorem finite {a d D : ℝ} (ha : 0<a) (hd : 0<d) (hD : 0≤D)
    (H : ∀ n : ℕ,0<n → ‖cutoff n-endpoint‖≤D*(n:ℝ)^(-a))
    {m t N : ℕ} (hm : 0 < m) (ht : m≤t) (hN : 1≤N) :
    ‖tails (m+t) d 1 N‖≤2*D*constant a d*(m:ℝ)^(-(a/d)) := by
  let B := D*constant a d*(m:ℝ)^(-(a/d))
  have bn : 0≤B := mul_nonneg (mul_nonneg hD (constant_pos ha hd).le) (rpow_nonneg (Nat.cast_nonneg _) _)
  have each (n : ℕ) (hn : 0<n) :
      ‖step (m+t) d n • (cutoff n-endpoint)‖ ≤ B*(step m d n+step t d n) := by
    let v := loss d (n+1)^m
    let u := step m d n+step t d n
    have nn : 0≤u := add_nonneg (step_nonneg hd.le hn m) (step_nonneg hd.le hn t)
    have M : (n:ℝ)^(-a)*v≤constant a d*(m:ℝ)^(-(a/d)) := layer ha hd hn hm
    rw [norm_smul,Real.norm_of_nonneg (step_nonneg hd.le hn _)]
    calc _ ≤ (v*u)*(D*(n:ℝ)^(-a)) := mul_le_mul (split hd.le hn ht) (H n hn) (norm_nonneg _)
                       (mul_nonneg (pow_nonneg (loss_bounds hd.le (Nat.succ_pos n)).1 _) nn)
         _ = (D*((n:ℝ)^(-a)*v))*u := by ring
         _ ≤ B*u := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left M hD).trans_eq (by dsimp [B];ring)) nn
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (s:=Ico 1 N) (fun n hn => each n (mem_Ico.mp hn).1)).trans
  rw [←mul_sum,sum_add_distrib]
  have h := add_le_add (total hd.le m hN) (total hd.le t hN)
  exact (mul_le_mul_of_nonneg_left h bn).trans_eq (by dsimp [B];ring)

#print axioms finite
end Arxiv.«2501.03234».ThetaHardyLatticeTail
