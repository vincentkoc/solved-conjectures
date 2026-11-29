import ThetaHardyRotationLargeQuotient
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! The cost of the small rotation quotients is little-o of the square root, with an elementary power majorant. -/
noncomputable section
open Real Filter
namespace Arxiv.«2501.03234».ThetaHardyInverseBudget

def base (p : ℕ) := Nat.nthRoot 12 p
def threshold (p : ℕ) := (base p+1)^4
def overhead (p : ℕ) := 1+6*(threshold p*Nat.log 2 (2*p))

lemma cube (p : ℕ) : p<(threshold p)^3 := by
  have h := Nat.lt_pow_nthRoot_add_one (by decide : 12≠0) p
  simpa [threshold,base,←pow_mul] using h

lemma finite {p : ℕ} (hp : 0<p) :
    overhead p≤1249*(base p)^5 ∧ (base p)^6≤√(p:ℝ) := by
  let N := base p
  have np : 1≤N := (Nat.le_nthRoot_iff (by decide : 12≠0)).mpr (by simpa using (show 1≤p by omega))
  have small : p<(N+1)^12 := Nat.lt_pow_nthRoot_add_one (by decide) p
  have g : N^12≤p := Nat.pow_nthRoot_le (Or.inl (by decide : 12≠0))
  have pow : (N+1)^12≤2^(12*N) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (show N+1≤2^N from Nat.lt_two_pow_self) 12
  have upper : 2*p≤2^(12*N+1) := by
    rw [pow_succ,Nat.mul_comm (2^(12*N)) 2]
    exact Nat.mul_le_mul_left 2 (small.le.trans pow)
  have logb : Nat.log 2 (2*p)≤12*N+1 := by
    simpa [Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right upper (b:=2)
  have th : threshold p≤16*N^4 := by
    have z := Nat.pow_le_pow_left (show N+1≤2*N by omega) 4
    simpa [threshold,N,mul_pow] using z
  constructor
  · have l : Nat.log 2 (2*p)≤13*N := logb.trans (by omega)
    have e := Nat.mul_le_mul th l
    have n5 : 1≤N^5 := Nat.one_le_pow 5 N np
    change 1+6*(threshold p*Nat.log 2 (2*p))≤1249*N^5
    nlinarith only [e,n5]
  · change (N:ℝ)^6≤√(p:ℝ)
    apply (le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    rw [←pow_mul]
    exact_mod_cast g

theorem negligible {c : ℝ} (hc : 0<c) : ∀ᶠ p : ℕ in atTop,(overhead p:ℝ)<c*√(p:ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1249/c)
  have Kpos : 0<K := by exact_mod_cast ((div_pos (by norm_num : (0:ℝ)<1249) hc).trans hK)
  filter_upwards [eventually_ge_atTop (K^12),eventually_gt_atTop 0] with p pk pp
  have kn : K≤base p := (Nat.le_nthRoot_iff (by decide : 12≠0)).mpr pk
  have n : 0<(base p:ℝ) := Nat.cast_pos.mpr (Kpos.trans_le kn)
  have z := (div_lt_iff₀ hc).mp hK
  have k := mul_le_mul_of_nonneg_right (show (K:ℝ)≤base p by exact_mod_cast kn) hc.le
  have v := mul_lt_mul_of_pos_right (z.trans_le k) (pow_pos n 5)
  obtain ⟨a,b⟩ := finite pp
  have e : (overhead p:ℝ)≤1249*(base p:ℝ)^5 := by exact_mod_cast a
  nlinarith only [e,v,mul_le_mul_of_nonneg_left b hc.le]

end Arxiv.«2501.03234».ThetaHardyInverseBudget
#print axioms Arxiv.«2501.03234».ThetaHardyInverseBudget.negligible
