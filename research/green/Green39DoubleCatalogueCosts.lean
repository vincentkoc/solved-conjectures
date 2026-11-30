import Green39DoubleSelectionBudgets
import Green39SelectionPowerCosts
import Green39TypicalPairMaximum

/-! # Uniform costs of two positive-sum selections on the critical slice -/

open Real Green39DoubleSelectionBudgets Green39TypicalPairMaximum
namespace Green39DoubleCatalogueCosts

theorem selection_costs {k N m : ℕ} (z : ℝ) (zz : 1≤z) (large : 40*z^2 ≤ exp (z/2))
    (ek : exp z=k) (np : 0<N) (lg : log (N:ℝ) ≤ 4*z)
    (budget : (m:ℝ) ≤ k*z) (lev : ((2*levels k:ℕ):ℝ) ≤ 20*z) :
    (2*levels k)*m^2 < (fibre z)^2*k ∧ probe z ≤ k ∧
    (N*N.choose (probe z)*((fibre z)*(probe z))^(short z) < k^(short z)) ∧
    (∀ n : ℕ, k≤n → n ≤ m → N*(n-probe z)^(short z) < n^(short z)) := by
  obtain ⟨small,half,fit,first,last,_⟩ := bounds zz large
  rw [ek] at small half fit last
  have zp := zero_lt_one.trans_le zz
  have kk : (0:ℝ)<k := ek ▸ exp_pos z
  have pos : 0<k := by exact_mod_cast kk
  have pp : probe z ≤ k := by exact_mod_cast fit
  refine ⟨?_,pp,?_,?_⟩
  · exact_mod_cast (mul_le_mul lev (pow_le_pow_left₀ (by positivity) budget 2) (by positivity) (by positivity)).trans_lt small
  · apply Green39SelectionPowerCosts.first pos np np
    · exact_mod_cast half
    · linarith only [lg,first,mul_le_mul_of_nonneg_left lg (show 0≤(probe z:ℝ) by positivity)]
  · intro n kn nm
    apply Green39SelectionPowerCosts.second (pos.trans_le kn) np (pp.trans kn)
    have nr := (show (n:ℝ)≤ m by exact_mod_cast nm).trans budget
    exact (mul_le_mul lg nr (by positivity) (by positivity)).trans_lt last

theorem catalogue_exp {N h : ℕ} (np : 2≤N) {z : ℝ} (zz : 1≤z)
    (logcap : log (N:ℝ) ≤ 4*z) (hs : (h:ℝ) ≤ 201*exp (z/2)*z^4) :
    (((h+1)*(h+1)*N^(h+h):ℕ):ℝ) ≤ exp (4000*exp (z/2)*z^5) := by
  have self : h+1 ≤ N^h := (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=h))).trans (Nat.pow_le_pow_left np _)
  have both := Nat.mul_le_mul self self
  rw [←pow_add] at both
  have co := Nat.mul_le_mul_right (N^(h+h)) both
  rw [←pow_add] at co
  have co' : (((h+1)*(h+1)*N^(h+h):ℕ):ℝ) ≤ (N:ℝ)^((h+h)+(h+h)) := by exact_mod_cast co
  apply co'.trans
  rw [show (N:ℝ)^((h+h)+(h+h))=exp ((((h+h)+(h+h):ℕ):ℝ)*log N) by rw [exp_nat_mul,exp_log (by exact_mod_cast (show 0<N by omega))]]
  apply exp_le_exp.mpr
  push_cast
  have zp := zero_lt_one.trans_le zz
  nlinarith only [mul_le_mul_of_nonneg_left logcap (show 0≤(h:ℝ) by positivity),mul_le_mul_of_nonneg_right hs zp.le,
    mul_nonneg (exp_pos (z/2)).le (pow_nonneg zp.le 5)]

theorem entropy_gap {z a : ℝ} (zz : 1≤z)
    (dom : 8100*z^7 ≤ exp ((1/2-2*a)*z)) :
    4000*exp (z/2)*z^5-exp ((1-2*a)*z)/(2*z^2) ≤ -z := by
  have zp := zero_lt_one.trans_le zz
  have split : exp ((1-2*a)*z) = exp (z/2)*exp ((1/2-2*a)*z) := by rw [←exp_add];congr 1;ring
  have ee : 1 ≤ exp (z/2) := one_le_exp (by positivity)
  have bound : 4050*exp (z/2)*z^5 ≤ exp ((1-2*a)*z)/(2*z^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [split]
    nlinarith only [mul_le_mul_of_nonneg_left dom (exp_pos (z/2)).le]
  have z4 : z ≤ z^5 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ zz (n:=4)) zp.le]
  nlinarith only [bound,z4,mul_le_mul_of_nonneg_right ee (pow_nonneg zp.le 5),zp.le]

#print axioms selection_costs
#print axioms catalogue_exp
#print axioms entropy_gap

end Green39DoubleCatalogueCosts
