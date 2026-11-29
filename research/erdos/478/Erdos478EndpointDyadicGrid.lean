import Erdos478EndpointValuationBudget

/-! A simultaneous logarithmic budget over dyadic spans and box widths. -/
namespace Erdos478.EndpointSpacing
open Finset Real
open scoped Classical
noncomputable section

def grid (X : ℕ) := (range (Nat.log 2 X+1)) ×ˢ (range (Nat.log 2 X+1))

def gridMass (p X : ℕ) : ℝ :=
  ∑ c∈grid X, boxWeight p (2*2^c.1) (2^c.2)

theorem gridMass_nonneg (p X : ℕ) : 0≤gridMass p X := sum_nonneg fun _ _ => boxWeight_nonneg ..

theorem gridMass_mono (p : ℕ) : Monotone (gridMass p) := by
  intro X Y h
  have s : range (Nat.log 2 X+1)⊆range (Nat.log 2 Y+1) :=
    range_mono (Nat.succ_le_succ (Nat.log_mono_right h))
  apply sum_le_sum_of_subset_of_nonneg (product_subset_product s s)
  intro _ _ _
  exact boxWeight_nonneg ..

theorem grid_member {p X H R : ℕ} (h : H≤X) (r : R≤X) :
    boxWeight p (2*2^(Nat.log 2 H)) (2^(Nat.log 2 R))≤gridMass p X := by
  apply single_le_sum (fun c _ => boxWeight_nonneg p (2*2^c.1) (2^c.2))
    (a:=(Nat.log 2 H,Nat.log 2 R))
  apply mem_product.mpr
  change Nat.log 2 H∈range (Nat.log 2 X+1) ∧ Nat.log 2 R∈range (Nat.log 2 X+1)
  exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h)),mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right r))⟩

theorem grid_budget (P : Finset ℕ) {X : ℕ} (hx : 2≤X) :
    ∑ p∈P, gridMass p X*log p ≤ (216/(log 2)^2)*(log (X:ℝ))^3 := by
  have one : (2:ℝ)≤X := by exact_mod_cast hx
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have L := log_le_log (by norm_num : (0:ℝ)<2) one
  have base : 0<X := by omega
  have q : ((2:ℝ)^Nat.log 2 X)≤X := by exact_mod_cast Nat.pow_log_le_self 2 base.ne'
  have lg := log_le_log (by positivity : (0:ℝ)<(2:ℝ)^Nat.log 2 X) q
  rw [log_pow] at lg
  have N : (Nat.log 2 X+1:ℕ) ≤ (2*log (X:ℝ)/log 2:ℝ) := by
    rw [le_div_iff₀ lp,Nat.cast_add,Nat.cast_one]
    linarith
  have H (c : ℕ×ℕ) (hc : c∈grid X) : ∑ p∈P,boxWeight p (2*2^c.1) (2^c.2)*log p≤54*log (X:ℝ) := by
    have hmem := mem_range.mp (mem_product.mp hc).1
    have q' : (2:ℕ)^c.1≤X := Nat.pow_le_of_le_log base.ne' (by omega)
    have qx : (2:ℝ)^c.1≤X := by exact_mod_cast q'
    have xx : 2*(X:ℝ)+1≤(X:ℝ)^3 := by nlinarith [sq_nonneg ((X:ℝ)-2),mul_nonneg (sub_nonneg.mpr one) (sq_nonneg (X:ℝ))]
    have le := log_le_log (by positivity : (0:ℝ)<2*(2:ℝ)^c.1+1) (show 2*(2:ℝ)^c.1+1≤(X:ℝ)^3 by linarith)
    rw [log_pow] at le
    have e := box_log_budget P (by positivity : 0<(2*2^c.1:ℕ)) (by positivity : 0<(2^c.2:ℕ))
    push_cast at e
    norm_num only [Nat.cast_ofNat] at le e
    linarith only [le,e]
  simp only [gridMass,sum_mul]
  rw [sum_comm]
  apply (sum_le_sum H).trans
  rw [sum_const,nsmul_eq_mul]
  simp only [grid,card_product,card_range,Nat.cast_mul]
  have m := mul_le_mul N N (by positivity) (by positivity)
  have z := mul_le_mul_of_nonneg_right m (by positivity : 0≤54*log (X:ℝ))
  convert z using 1; ring

#print axioms grid_member
#print axioms grid_budget
end
end Erdos478.EndpointSpacing
