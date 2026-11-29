import ThetaHardyLatticeEnvelope
import Mathlib.Algebra.Ring.GeomSum

/-! Extrapolation sees every fixed product layer if the degree spacing is small compared with log(k+1). -/
noncomputable section
open Filter Topology Real Finset
namespace Arxiv.«2501.03234».ThetaHardyDegreeSpacing
open ThetaHardyBinomialWeights ThetaHardyLatticeEnvelope

def spacing (k : ℕ) (d : ℝ) := d/log ((k:ℝ)+1)

lemma geom {u : ℝ} (hu : 0≤u) (h1 : u≤1) {k : ℕ} (hk : 0<k) :
    (k:ℝ)*(1-u)*u^k≤u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have s : (↑(t+1):ℝ)*u^t≤∑ j∈range (t+1),u^j := by
    rw [←show (∑ _j∈range (t+1),u^t)=(↑(t+1):ℝ)*u^t by simp]
    apply sum_le_sum
    intro j hj
    exact pow_le_pow_of_le_one hu h1 (by have := mem_range.mp hj;omega)
  have b := mul_le_mul_of_nonneg_right s (sub_nonneg.mpr h1)
  have eq := geom_sum_mul u (t+1)
  have z := pow_nonneg hu (t+1)
  have v : (↑(t+1):ℝ)*(1-u)*u^t≤1 := by nlinarith only [b,eq,z]
  rw [pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right v hu]

lemma log_times_sqrt {x : ℝ} (hx : 0<x) : log x*sqrt x≤2*x := by
  have l := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at l
  nlinarith only [mul_le_mul_of_nonneg_right l (sqrt_nonneg x),sq_sqrt hx.le,sqrt_nonneg x]

theorem layer {k M : ℕ} (hk : 0<k) (hM : 0<M) {d : ℝ} (hd : 0<d)
    (h : 2*spacing k d*log M≤1) :
    (loss d M)^k≤4*spacing k d*log M := by
  let x : ℝ := (k:ℝ)+1
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have xp : 1<x := by dsimp [x];linarith
  have xl : 0<log x := log_pos xp
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have ln : 0≤log (M:ℝ) := log_nonneg (by exact_mod_cast hM)
  have w : 2*(d*log (M:ℝ))≤log x := by
    change 2*(d/log x)*log M≤1 at h
    field_simp [xl.ne'] at h
    linarith only [h]
  have e : (M:ℝ)^d ≤ sqrt x := by
    apply (log_le_log_iff (rpow_pos_of_pos mp d) (sqrt_pos.mpr (zero_lt_one.trans xp))).mp
    rw [log_rpow mp,log_sqrt (zero_lt_one.trans xp).le]
    linarith only [w]
  obtain ⟨l₁,l₂⟩ := loss_bounds hd.le hM
  have a := geom l₁ l₂ hk
  have m : 1-loss d M=((M:ℝ)^d)⁻¹ := by
    rw [loss,sub_sub_cancel,multiplier_form hM,rpow_neg mp.le]
  rw [m] at a
  have f : (k:ℝ)*(loss d M)^k≤loss d M*(M:ℝ)^d := by
    calc _ = ((k:ℝ)*((M:ℝ)^d)⁻¹*(loss d M)^k)*(M:ℝ)^d := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right a (rpow_nonneg mp.le d)
  have y := (log_times_sqrt (zero_lt_one.trans xp)).trans (show 2*x≤4*(k:ℝ) by
    dsimp [x];linarith only [show (1:ℝ)≤k by exact_mod_cast hk])
  have g := f.trans (mul_le_mul (log_bound d hM) e (rpow_nonneg mp.le d) (mul_nonneg hd.le ln))
  change _≤4*(d/log x)*log M
  rw [show 4*(d/log x)*log M=4*(d*log M)/log x by ring,le_div_iff₀ xl]
  apply le_of_mul_le_mul_left ?_ kp
  calc _ = ((k:ℝ)*(loss d M)^k)*log x := by ring
       _ ≤ (d*log M*sqrt x)*log x := mul_le_mul_of_nonneg_right g xl.le
       _ = (d*log M)*(log x*sqrt x) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left y (mul_nonneg hd.le ln)).trans_eq (by ring)

#print axioms geom
#print axioms layer
end Arxiv.«2501.03234».ThetaHardyDegreeSpacing
