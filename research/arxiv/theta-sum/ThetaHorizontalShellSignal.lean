import ThetaHorizontalThinClasses

/-! Every signal on this dyadic shell belongs to the same exceptional set of units. -/
namespace Arxiv.«2501.03234».ThetaHorizontalShellSignal
open Finset Real ThetaHorizontalWitness ThetaHorizontalThinClasses ThetaHorizontalCommonPeriod
open ThetaHorizontalGridExceptions
noncomputable section

def budget (k : ℕ) := 2^50*(k+1)^2
def classes (k : ℕ) := bad (2^k) (budget k)
def fraction (k : ℕ) := ((classes k).card:ℝ)/(period (2*2^k)).totient

theorem contains {k N : ℕ} (hk : 4≤k) (hfit : 8*budget k≤2^k)
    (hn : N∈Icc (2^k) (2*2^k)) (u : (ZMod (period (2*2^k)))ˣ)
    (hs : horizontalSignal (u:ZMod (period (2*2^k))).val N) : u∈classes k := by
  classical
  let X := 2^k
  let M := budget k
  have hM : 0<M := by dsimp [M,budget];positivity
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hX : (0:ℝ)<X := by dsimp [X];positivity
  have hlo : X≤N := (mem_Icc.mp hn).1
  have hhi : N≤2*X := (mem_Icc.mp hn).2
  have hlo' : (X:ℝ)≤N := by exact_mod_cast hlo
  have hhi' : (N:ℝ)≤2*(X:ℝ) := by exact_mod_cast hhi
  have hx : (X:ℝ)=(2:ℝ)^k := by simp [X]
  have hr : log (X:ℝ)=(k:ℝ)*log 2 := by rw [hx,log_pow]
  have hr' : log (2*(X:ℝ))=((k:ℝ)+1)*log 2 := by rw [log_mul (by norm_num) hX.ne',hr];ring
  have hN : (0:ℝ)<N := hX.trans_le hlo'
  have hl : 1<log (N:ℝ) := by
    have H := log_le_log hX hlo'
    rw [hr] at H
    have hk' : (4:ℝ)≤k := by exact_mod_cast hk
    nlinarith only [H,mul_le_mul_of_nonneg_right hk' (show 0≤log 2 by positivity),log_two_gt_d9]
  have hU : log (N:ℝ)≤k+1 := by
    apply (log_le_log hN hhi').trans
    rw [hr']
    have hh : log 2≤1 := by linarith only [log_two_lt_d9]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤k+1 by positivity)
  have hV : log (log (N:ℝ))≤k+1 := (log_le_self (by linarith)).trans hU
  have hW : 0<log (log (N:ℝ)) := log_pos hl
  have hm : (M:ℝ)=2^50*((k:ℝ)+1)^2 := by norm_num [M,budget]
  obtain ⟨j,hj,hmag,hbig⟩ := hs
  apply mem_filter.mpr
  refine ⟨mem_univ _,N,mem_Icc.mpr ⟨?_,hhi⟩,j,hj,?_,?_⟩
  · exact (Nat.div_le_self ..).trans hlo
  · have hj' : ((j.natAbs:ℕ):ℝ)=|(j:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    have H' : 2199023255552*(N:ℝ)*(log (N:ℝ))^2≤2199023255552*(2*X)*((k:ℝ)+1)^2 := by gcongr
    have hx' : 2199023255552*(2*(X:ℝ))*((k:ℝ)+1)^2≤(M:ℝ)*X := by rw [hm];nlinarith only [mul_nonneg hX.le (sq_nonneg ((k:ℝ)+1))]
    exact_mod_cast (show ((j.natAbs:ℕ):ℝ)≤(M:ℝ)*X from hj'.le.trans (hmag.trans (H'.trans hx')))
  · have H := (mesh_bounds hM hfit).2.1
    have hd : (mesh X M:ℝ)*(8*M)≤X := by exact_mod_cast H
    have hnum : (X:ℝ)/(2*M)+2*(mesh X M:ℝ)≤(X:ℝ)/M := by
      field_simp [hM'.ne']
      linarith only [hd]
    have hden : 268435456*log (N:ℝ)*log (log (N:ℝ))≤M := by
      apply (mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤268435456)) hV hW.le (by positivity)).trans
      rw [hm];nlinarith only [sq_nonneg ((k:ℝ)+1)]
    exact hnum.trans_lt ((div_le_div₀ hN.le hlo' (by positivity) hden).trans_lt hbig)

#print axioms contains
end
end Arxiv.«2501.03234».ThetaHorizontalShellSignal
