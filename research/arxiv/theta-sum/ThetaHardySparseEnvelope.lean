import ThetaHardyDegreeScale
import ThetaHardyLatticeEnvelope

/-! A lower bound on d/log(k+1) supplies a summable majorant independent of k. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardySparseEnvelope

def exponent (δ : ℝ) := δ*log 2/2
def response (k : ℕ) (u : ℝ) := 1-(1-u)^k

lemma elementary (k : ℕ) {u : ℝ} (h : 0≤u) (h' : u≤1) :
    0≤response k u ∧ response k u≤1 ∧ response k u≤(k:ℝ)*u := by
  have pw := pow_le_one₀ (sub_nonneg.mpr h') (sub_le_self 1 h) (n:=k)
  refine ⟨sub_nonneg.mpr pw,sub_le_self _ (pow_nonneg (sub_nonneg.mpr h') _),?_⟩
  clear pw
  induction k with
  | zero => simp [response]
  | succ k ih =>
    unfold response at ih ⊢
    rw [pow_succ,Nat.cast_add_one]
    have a := mul_le_mul_of_nonneg_right (pow_le_one₀ (sub_nonneg.mpr h') (sub_le_self 1 h) (n:=k)) h
    nlinarith only [ih,a]

lemma positive {δ : ℝ} (hδ : 0<δ) : 0<exponent δ := by
  unfold exponent
  positivity

theorem majorant {k : ℕ} (hk : 0<k) {δ d x : ℝ} (hδ : 0<δ) (h : δ*log ((k:ℝ)+1)≤d)
    (hx : 0≤x) (hx1 : x≤1) : response k (x^d)≤2*x^(exponent δ) := by
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have lp : 0<log ((k:ℝ)+1) := log_pos (by linarith)
  have dp := (mul_pos hδ lp).trans_le h
  have ep := positive hδ
  have b := elementary k (rpow_nonneg hx d) (rpow_le_one hx hx1 dp.le)
  by_cases xz : x=0
  · simp [xz,response,zero_rpow dp.ne',zero_rpow ep.ne']
  have xp := lt_of_le_of_ne hx (Ne.symm xz)
  have ln := log_nonpos hx hx1
  have log2 : 0<log 2 := log_pos (by norm_num)
  have h2 : log 2≤log ((k:ℝ)+1) := log_le_log (by norm_num) (by
    linarith only [show (1:ℝ)≤k by exact_mod_cast hk])
  have de : exponent δ≤d/2 := by
    unfold exponent
    linarith only [h,mul_le_mul_of_nonneg_left h2 hδ.le]
  by_cases small : 2≤δ*(-log x)
  · have v : log ((k:ℝ)+1)+(d/2)*log x≤0 := by
      nlinarith only [mul_le_mul_of_nonneg_right h (neg_nonneg.mpr ln),mul_le_mul_of_nonneg_right small lp.le]
    have A : ((k:ℝ)+1)*x^(d/2)≤1 := by
      rw [←log_le_log_iff (mul_pos (by positivity) (rpow_pos_of_pos xp _)) zero_lt_one,
        log_mul (by positivity) (rpow_pos_of_pos xp _).ne',log_rpow xp,log_one]
      linarith only [v]
    have u := rpow_le_rpow_of_exponent_ge xp hx1 de
    have a : (k:ℝ)*x^(d/2)≤1 := (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ)≤k+1) (rpow_nonneg hx _)).trans A
    have eq : x^d=x^(d/2)*x^(d/2) := by rw [←rpow_add xp];congr 1;ring
    calc response k (x^d) ≤ (k:ℝ)*x^d := b.2.2
         _ = ((k:ℝ)*x^(d/2))*x^(d/2) := by rw [eq];ring
         _ ≤ 1*x^(exponent δ) := mul_le_mul a u (rpow_nonneg hx _) zero_le_one
         _ ≤ 2*x^(exponent δ) := by linarith only [rpow_nonneg hx (exponent δ)]
  · have z : -(log 2)≤log x*exponent δ := by
      unfold exponent
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge small) log2.le]
    have B : (2:ℝ)⁻¹≤x^(exponent δ) := by
      rw [←log_le_log_iff (by norm_num : (0:ℝ)<2⁻¹) (rpow_pos_of_pos xp _),log_inv,log_rpow xp]
      simpa only [mul_comm] using z
    linarith only [b.2.1,B]

#print axioms elementary
#print axioms majorant
end Arxiv.«2501.03234».ThetaHardySparseEnvelope
