import Green39ThreeSetScales

/-! # The entropy of three short lists below the two-thirds threshold -/

open Real Filter Topology

namespace Green39ThreeListEntropy

theorem code_bound {s v N : ℕ} {z t : ℝ} (np : 2 ≤ N) (zz : 1 ≤ z) (tt : 1 ≤ t)
    (logs : log (N:ℝ) ≤ 4*z) (ss : (s:ℝ) ≤ 2*t^32) (vv : (v:ℝ) ≤ 2000000*t^32*z^2) :
    (((s+1)*(s+1)*(v+1)*N^(s+s+v):ℕ):ℝ) ≤ exp (20000000*t^32*z^3) := by
  have sp : ∀ u : ℕ,u+1 ≤ N^u := fun u => (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=u))).trans (Nat.pow_le_pow_left np _)
  have cost : (s+1)*(s+1)*(v+1)*N^(s+s+v) ≤ N^(s+s+v+(s+s+v)) := by
    rw [pow_add N (s+s+v)]
    apply Nat.mul_le_mul_right
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (sp _) (sp _)) (sp _)
  have base : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  apply (show (((s+1)*(s+1)*(v+1)*N^(s+s+v):ℕ):ℝ) ≤ (N:ℝ)^(s+s+v+(s+s+v)) by exact_mod_cast cost).trans
  rw [show (N:ℝ)^(s+s+v+(s+s+v))=exp (((s+s+v+(s+s+v):ℕ):ℝ)*log N) by rw [exp_nat_mul,exp_log base]]
  apply exp_le_exp.mpr
  push_cast
  have grow : t^32 ≤ t^32*z^2 := by
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ zz (n:=2)) (pow_nonneg (zero_le_one.trans tt) 32)
  have r : (s:ℝ)+s+v+(s+s+v) ≤ 4000008*t^32*z^2 := by linarith only [ss,vv,grow]
  have h := mul_le_mul r logs (log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by positivity)
  nlinarith only [h,mul_nonneg (pow_nonneg (zero_le_one.trans tt) 32) (pow_nonneg (zero_le_one.trans zz) 3)]

theorem separation {a : ℝ} (gap : a<2/3) :
    ∀ᶠ z : ℝ in atTop,
      20000000*exp (z/3)*z^3 + (5*z-exp ((1-a)*z)/z) ≤ -z := by
  filter_upwards [Green39TripleEntropy.polynomial_domination (C:=20000006) (sub_pos.mpr gap) (by norm_num) 4,
    eventually_ge_atTop (1:ℝ)] with z large zz
  have zp := zero_lt_one.trans_le zz
  have e : 1 ≤ exp (z/3) := one_le_exp (by positivity)
  have save := mul_le_mul_of_nonneg_left large (exp_pos (z/3)).le
  have split : exp ((1-a)*z)=exp (z/3)*exp ((2/3-a)*z) := by rw [←exp_add];congr 1;ring
  have bound : 20000006*exp (z/3)*z^3 ≤ exp ((1-a)*z)/z := by
    rw [le_div_iff₀ zp,split]
    linarith only [show (20000006:ℝ)*exp (z/3)*z^3*z = exp (z/3)*(20000006*z^4) by ring,save]
  have z3 : z ≤ z^3 := by simpa using pow_le_pow_right₀ zz (by decide : 1 ≤ 3)
  have extra : z ≤ exp (z/3)*z^3 := z3.trans (by simpa using mul_le_mul_of_nonneg_right e (pow_nonneg zp.le 3))
  linarith only [bound,extra]

#print axioms code_bound
#print axioms separation

end Green39ThreeListEntropy
