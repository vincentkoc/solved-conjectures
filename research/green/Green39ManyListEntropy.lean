import Green39ManyTestScales

/-! # Catalogue entropy at the fixed-order threshold -/

open Real Filter Topology

namespace Green39ManyListEntropy

theorem code_bound {h s v N : ℕ} {z t C : ℝ} (np : 2≤N) (zz : 1≤z) (tt : 1≤t) (cp : 0≤C)
    (logs : log (N:ℝ)≤4*z) (ss : (s:ℝ)≤2*t^8) (vv : (v:ℝ)≤C*t^8*z^2) :
    (((s+1)^h*(v+1)*N^(h*s+v):ℕ):ℝ) ≤ exp (8*(2*h+C)*t^8*z^3) := by
  have sp : ∀ u : ℕ,u+1 ≤ N^u := fun u => (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=u))).trans (Nat.pow_le_pow_left np _)
  have cost : (s+1)^h*(v+1)*N^(h*s+v) ≤ N^(h*s+v+(h*s+v)) := by
    rw [pow_add N (h*s+v)]
    apply Nat.mul_le_mul_right
    rw [pow_add,Nat.mul_comm h s,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (sp _) _) (sp _)
  have base : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  apply (show (((s+1)^h*(v+1)*N^(h*s+v):ℕ):ℝ) ≤ (N:ℝ)^(h*s+v+(h*s+v)) by exact_mod_cast cost).trans
  rw [show (N:ℝ)^(h*s+v+(h*s+v))=exp (((h*s+v+(h*s+v):ℕ):ℝ)*log N) by rw [exp_nat_mul,exp_log base]]
  apply exp_le_exp.mpr
  push_cast
  have grow : t^8 ≤ t^8*z^2 := by
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ zz (n:=2)) (pow_nonneg (zero_le_one.trans tt) 8)
  have hs := mul_le_mul_of_nonneg_left (ss.trans (mul_le_mul_of_nonneg_left grow (by norm_num : (0:ℝ)≤2))) (show 0≤(h:ℝ) by positivity)
  have bound : (h:ℝ)*s+v+(h*s+v) ≤ (2*(2*h+C))*t^8*z^2 := by linarith only [hs,vv]
  have all := mul_le_mul bound logs (log_nonneg (by exact_mod_cast (show 1≤N by omega))) (by positivity)
  exact all.trans_eq (by ring)

theorem separation {a b C : ℝ} (bp : 0≤b) (cp : 0≤C) (gap : a<1-b) :
    ∀ᶠ z : ℝ in atTop,C*exp (b*z)*z^3 + (5*z-exp ((1-a)*z)/z) ≤ -z := by
  filter_upwards [Green39TripleEntropy.polynomial_domination (C:=C+6) (sub_pos.mpr gap) (by positivity) 4,
    eventually_ge_atTop (1:ℝ)] with z large zz
  have zp := zero_lt_one.trans_le zz
  have e : 1≤exp (b*z) := one_le_exp (by positivity)
  have save := mul_le_mul_of_nonneg_left large (exp_pos (b*z)).le
  have split : exp ((1-a)*z)=exp (b*z)*exp ((1-b-a)*z) := by rw [←exp_add];congr 1;ring
  have bound : (C+6)*exp (b*z)*z^3 ≤ exp ((1-a)*z)/z := by
    rw [le_div_iff₀ zp,split]
    linarith only [show (C+6)*exp (b*z)*z^3*z = exp (b*z)*((C+6)*z^4) by ring,save]
  have z3 : z≤z^3 := by simpa using pow_le_pow_right₀ zz (by decide : 1≤3)
  have extra : z≤exp (b*z)*z^3 := z3.trans (by simpa using mul_le_mul_of_nonneg_right e (pow_nonneg zp.le 3))
  linarith only [bound,extra]

#print axioms code_bound
#print axioms separation

end Green39ManyListEntropy
