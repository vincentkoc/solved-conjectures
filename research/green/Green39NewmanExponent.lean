import Green39NewmanSliceTail
import Green39DoubleCatalogueCosts

/-! # The linear exponential saving for fixed translate covers -/

open Real Green39NewmanSliceTail

namespace Green39NewmanExponent

theorem linear_penalty {N k m : ℕ} {a z : ℝ} (kp : (0:ℝ)<k) (mp : (0:ℝ) < m)
    (zp : 0<z) (size : (k:ℝ)^2≤N) (budget : (m:ℝ)≤k*z)
    (room : 0<(N:ℝ)-k-m) (ratio : (k:ℝ)*m≤(a*z)*(N-k-m)) (az : 0 ≤ a*z) (ek : exp z=k) :
    exp ((1-a)*z)/z ≤ exponent N k m := by
  have np := (sq_pos_of_pos kp).trans_le size
  have den : 0<(N:ℝ)-k := by linarith only [room,mp]
  let q := 1-(k:ℝ)/N
  have qq : 0<q := sub_pos.mpr ((div_lt_one np).mpr (by linarith only [den]))
  have qeq : q=((N:ℝ)-k)/N := by unfold q;field_simp
  have loglow := one_sub_inv_le_log_of_pos qq
  have ident : 1-q⁻¹ = -(k:ℝ)/(N-k) := by rw [qeq];field_simp [den.ne'];ring
  rw [ident] at loglow
  have rat : (k:ℝ)*m ≤ (a*z)*(N-k) := by nlinarith only [ratio,mul_nonneg az mp.le]
  have mrat : -a*z ≤ (m:ℝ)*(-(k:ℝ)/(N-k)) := by
    calc
      _ ≤ -((k:ℝ)*m)/(N-k) := (le_div_iff₀ den).mpr (by nlinarith only [rat])
      _ = _ := by ring
  have mlog := mrat.trans (mul_le_mul_of_nonneg_left loglow mp.le)
  have pw : exp (-a*z) ≤ q^m := by simpa only [exp_nat_mul,exp_log qq] using exp_le_exp.mpr mlog
  have large : (k:ℝ)^2*exp (-a*z) ≤ (N:ℝ)*q^m := mul_le_mul size pw (exp_pos _).le np.le
  have split : exp ((1-a)*z)=(k:ℝ)*exp (-a*z) := by rw [←ek,←exp_add];congr 1;ring
  unfold exponent
  change exp ((1-a)*z)/z ≤ (N:ℝ)*q^m/m
  rw [split]
  apply (div_le_div_iff₀ zp mp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left budget (mul_pos kp (exp_pos (-a*z))).le,mul_le_mul_of_nonneg_right large zp.le]

theorem entropy_gap {a z : ℝ} (zz : 1≤z) (dom : 8100*z^7 ≤ exp ((1/2-a)*z)) :
    4000*exp (z/2)*z^5+5*z-exp ((1-a)*z)/z ≤ -z := by
  have eq : 2*(a/2)=a := by ring
  have gap := Green39DoubleCatalogueCosts.entropy_gap (a:=a/2) zz (by rwa [eq])
  rw [eq] at gap
  have zp := zero_lt_one.trans_le zz
  have zz2 : 1 ≤ z^4 := one_le_pow₀ zz
  have big : z ≤ exp (z/2)*z^5 := by
    have ee : 1≤exp (z/2) := one_le_exp (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right zz2 zp.le,mul_le_mul_of_nonneg_right ee (pow_nonneg zp.le 5)]
  have twice : 2*(exp ((1-a)*z)/(2*z^2)) ≤ exp ((1-a)*z)/z := by
    field_simp
    exact zz
  linarith only [gap,big,twice,zp.le]

#print axioms linear_penalty
#print axioms entropy_gap

end Green39NewmanExponent
