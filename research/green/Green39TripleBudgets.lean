import Green39UnrestrictedCoverBound
import Green39FewImages

/-! # Integer budgets for a compressed triple-cover catalogue -/

open Finset Filter Real Green39FewImages Topology

namespace Green39TripleBudgets

noncomputable def sampleBudget (k : ℕ) : ℕ := ⌈exp (log k/2)⌉₊
noncomputable def shiftBudget (k : ℕ) : ℕ := ⌈exp (log k/2)*log k⌉₊

theorem budget_bounds {k : ℕ} (kp : 1 ≤ k) (large : 1 ≤ log (k:ℝ)) :
    0 < sampleBudget k ∧ sampleBudget k ≤ k ∧
    (k:ℝ)*log k ≤ (shiftBudget k:ℝ)*sampleBudget k ∧
    ((shiftBudget k+sampleBudget k:ℕ):ℝ) ≤ 4*exp (log k/2)*log k := by
  let z := log (k:ℝ)
  let y := exp (z/2)
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have zz : 1 ≤ z := large
  have ez : exp z=(k:ℝ) := exp_log kk
  have yp : 0<y := exp_pos _
  have yy : y*y=(k:ℝ) := by
    dsimp only [y]
    rw [←exp_add,show z/2+z/2=z by ring,ez]
  have y1 : 1 ≤ y := one_le_exp (by dsimp [z] at zz ⊢;linarith)
  have yz1 : 1 ≤ y*z := one_le_mul_of_one_le_of_one_le y1 zz
  have hs : (sampleBudget k:ℝ) < y+1 := Nat.ceil_lt_add_one yp.le
  have hh : (shiftBudget k:ℝ) < y*z+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.ceil_pos.mpr yp,Nat.ceil_le.mpr ?_,?_,?_⟩
  · change y ≤ (k:ℝ)
    nlinarith only [yy,mul_nonneg yp.le (sub_nonneg.mpr y1)]
  · have h := mul_le_mul (Nat.le_ceil (y*z)) (Nat.le_ceil y) yp.le (by positivity)
    change (k:ℝ)*z ≤ _
    calc
      _ = y*z*y := by rw [←yy];ring
      _ ≤ _ := h
  · push_cast
    change _ ≤ 4*y*z
    nlinarith only [hs.le,hh.le,yz1,mul_nonneg yp.le (sub_nonneg.mpr zz)]

theorem catalogue_exp {k N h s : ℕ} (np : 2 ≤ N) (kp : 1 ≤ k)
    (lg : log (N:ℝ) ≤ 4*log k) (budget : ((h+s:ℕ):ℝ) ≤ 4*exp (log k/2)*log k) :
    (((h+1)*(s+1)*N^(h+s):ℕ):ℝ) ≤ exp (32*exp (log k/2)*(log k)^2) := by
  have self (i : ℕ) : i+1 ≤ N^i :=
    (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=i))).trans (Nat.pow_le_pow_left np _)
  have both := Nat.mul_le_mul (self h) (self s)
  rw [←pow_add] at both
  have co : (h+1)*(s+1)*N^(h+s) ≤ N^(2*(h+s)) := by
    rw [two_mul,pow_add N (h+s) (h+s)]
    exact Nat.mul_le_mul_right _ both
  have co' : (((h+1)*(s+1)*N^(h+s):ℕ):ℝ) ≤ (N:ℝ)^(2*(h+s)) := by exact_mod_cast co
  apply co'.trans
  have nn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  calc
    (N:ℝ)^(2*(h+s)) = exp (((2*(h+s):ℕ):ℝ)*log N) := by rw [exp_nat_mul,exp_log nn]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have lz : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast kp)
      push_cast at budget ⊢
      nlinarith only [mul_le_mul_of_nonneg_right budget lz,
        mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ (h:ℝ)+s)]

#print axioms budget_bounds
#print axioms catalogue_exp

end Green39TripleBudgets
