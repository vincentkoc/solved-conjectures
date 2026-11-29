import ThetaHardyBinomialWeights
import ThetaHardyEndpointPowerSaving

/-! Uniform concentration of powers of the product-layer loss near the boundary of the Mellin lattice. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyLatticeEnvelope
open ThetaHardyBinomialWeights ThetaHardyEndpointWeights ThetaHardyEndpointPowerSaving

lemma gamma_bound {b x : ℝ} (hb : 0<b) (hx : 0<x) : x^b*exp (-x)≤b^b := by
  have l := log_le_sub_one_of_pos (div_pos hx hb)
  rw [log_div hx.ne' hb.ne'] at l
  have h := mul_le_mul_of_nonneg_right l hb.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hb.ne',one_mul] at h
  rw [rpow_def_of_pos hx,rpow_def_of_pos hb,←exp_add,exp_le_exp]
  linarith only [h,hb]

lemma peak {b u : ℝ} (hb : 0<b) (hu : 0<u) (hu' : u≤1) {m : ℕ} (hm : 0 < m) :
    u^b*(1-u)^m≤b^b*(m:ℝ)^(-b) := by
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have p : 1-u≤exp (-u) := by linarith only [add_one_le_exp (-u)]
  have G := gamma_bound hb (mul_pos mp hu)
  rw [mul_rpow mp.le hu.le] at G
  rw [rpow_neg mp.le,←div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos mp b)]
  have e : (exp (-u))^m=exp (-((m:ℝ)*u)) := by rw [←exp_nat_mul];congr 1;ring
  have B := pow_le_pow_left₀ (sub_nonneg.mpr hu') p m
  rw [e] at B
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B (rpow_nonneg hu.le b)) (rpow_nonneg mp.le b)).trans
    ((le_of_eq (by ring)).trans G)

lemma multiplier_form {d : ℝ} {n : ℕ} (_hn : 0<n) : multiplier d n=(n:ℝ)^(-d) := by
  rw [multiplier,one_div,inv_rpow (Nat.cast_nonneg _),rpow_neg (Nat.cast_nonneg _)]

theorem layer {a d : ℝ} (ha : 0<a) (hd : 0<d) {n m : ℕ} (hn : 0<n) (hm : 0 < m) :
    (n:ℝ)^(-a)*(loss d (n+1))^m≤(2:ℝ)^a*(a/d)^(a/d)*(m:ℝ)^(-(a/d)) := by
  let u := multiplier d (n+1)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have up : 0<u := by dsimp [u,multiplier];positivity
  have H := peak (div_pos ha hd) up (ThetaHardyEndpointBlocks.bound hd.le (Nat.succ_pos n)) hm
  have power : u^(a/d)=(↑(n+1):ℝ)^(-a) := by
    dsimp only [u]
    rw [multiplier_form (Nat.succ_pos n),←rpow_mul (by positivity),show (-d)*(a/d)= -a by field_simp]
  rw [power] at H
  have P : (n:ℝ)^(-a)≤(2:ℝ)^a*(↑(n+1):ℝ)^(-a) := by
    rw [rpow_neg np.le,rpow_neg (by positivity : (0:ℝ)≤↑(n+1)),←div_eq_mul_inv,←one_div,div_le_div_iff₀ (rpow_pos_of_pos np a) (rpow_pos_of_pos (by positivity) a),one_mul]
    rw [←mul_rpow (by norm_num : (0:ℝ)≤2) np.le]
    apply rpow_le_rpow (by positivity) _ ha.le
    push_cast
    linarith only [show 1≤(n:ℝ) by exact_mod_cast hn]
  calc _ ≤ ((2:ℝ)^a*(↑(n+1):ℝ)^(-a))*(loss d (n+1))^m := mul_le_mul_of_nonneg_right P (pow_nonneg (loss_bounds hd.le (Nat.succ_pos _)).1 _)
       _ = (2:ℝ)^a*((↑(n+1):ℝ)^(-a)*(1-u)^m) := by unfold loss;ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left H (rpow_nonneg (by norm_num) a)).trans_eq (by ring)

#print axioms peak
#print axioms layer
end Arxiv.«2501.03234».ThetaHardyLatticeEnvelope
