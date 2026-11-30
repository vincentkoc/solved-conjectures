import Erdos722RegularPackingEstimates
import Mathlib.Data.Nat.Choose.Bounds

/-! The five-point first moment, including all regular group actions of order at least 25. -/
namespace Erdos722.RegularPacking

theorem cast_choose_five {n : ℕ} (large : 5≤n) :
    (n.choose 5:ℝ)=(n:ℝ)*(n-1)*(n-2)*(n-3)*(n-4)/120 := by
  have eq : (n-4)*((n-3)*((n-2)*((n-1)*(n*1)))) = 120*n.choose 5 :=
    Nat.descFactorial_eq_factorial_mul_choose n 5
  have c := congrArg (Nat.cast : ℕ → ℝ) eq
  simp only [Nat.cast_mul,Nat.cast_sub (by omega : 4≤n),Nat.cast_sub (by omega : 3≤n),
    Nat.cast_sub (by omega : 2≤n),Nat.cast_sub (by omega : 1≤n),Nat.cast_one,Nat.cast_ofNat] at c
  linarith only [c]

theorem five_packing_budget {v b : ℕ} (large : 25≤v) (count : (b:ℝ)≤(v:ℝ)*(v-1)/20) :
    ((v-1:ℕ):ℝ)*((b.choose 2:ℝ)*(1/((v-5).choose 5:ℝ)) +
      b*(((v/5:ℕ):ℝ)/(v.choose 5:ℝ))) < 1 := by
  have hv : (25:ℝ)≤v := by exact_mod_cast large
  let u : ℝ := (v:ℝ)*(v-1)/20
  have up : 0≤u := by dsimp [u];exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have b2 : (b.choose 2:ℝ) ≤ u^2/2 := by
    calc
      _ ≤ (b:ℝ)^2/2 := by simpa [show Nat.factorial 2=2 by decide] using (Nat.choose_le_pow_div (α:=ℝ) 2 b)
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) count 2) (by norm_num)
  have floor : ((v/5:ℕ):ℝ)≤(v:ℝ)/5 := by
    apply (le_div_iff₀ (by norm_num)).2
    exact_mod_cast Nat.div_mul_le_self v 5
  have ca := cast_choose_five (by omega : 5≤v-5)
  rw [Nat.cast_sub (by omega : 5≤v),Nat.cast_ofNat] at ca
  have cb := cast_choose_five (n:=v) (by omega)
  rw [Nat.cast_sub (by omega : 1≤v),Nat.cast_one]
  calc
    _ ≤ ((v:ℝ)-1)*(u^2/2*(1/((v-5).choose 5:ℝ))+u*((v/5)/(v.choose 5:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact add_le_add (mul_le_mul_of_nonneg_right b2 (by positivity))
        (mul_le_mul count (div_le_div_of_nonneg_right floor (by positivity)) (by positivity) up)
    _ = ((3/20 : ℝ)*(v:ℝ)^2*(v-1)^3)/((v-5)*(v-6)*(v-7)*(v-8)*(v-9)) +
      ((6/5 : ℝ)*v*(v-1))/((v-2)*(v-3)*(v-4)) := by
      rw [ca,cb]
      dsimp [u]
      have h0 : (v:ℝ)≠0 := by linarith
      have h1 : (v:ℝ)-1≠0 := by linarith
      have h2 : (v:ℝ)-2≠0 := by linarith
      have h3 : (v:ℝ)-3≠0 := by linarith
      have h4 : (v:ℝ)-4≠0 := by linarith
      have h5 : (v:ℝ)-5≠0 := by linarith
      have h6 : (v:ℝ)-6≠0 := by linarith
      have h7 : (v:ℝ)-7≠0 := by linarith
      have h8 : (v:ℝ)-8≠0 := by linarith
      have h9 : (v:ℝ)-9≠0 := by linarith
      rw [show (v:ℝ)-5-1=v-6 by ring,
        show (v:ℝ)-5-2=v-7 by ring,
        show (v:ℝ)-5-3=v-8 by ring,
        show (v:ℝ)-5-4=v-9 by ring]
      field_simp [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
      ring
    _ < _ := five_regular_cost hv

theorem small_five_packing_budget {v b : ℕ} (lo : 21≤v) (hi : v<25) (count : b*10≤v.choose 2) :
    ((v-1:ℕ):ℝ)*((b.choose 2:ℝ)*(1/((v-5).choose 5:ℝ))+b*0) < 1 := by
  have le : b≤v.choose 2/10 := by omega
  have ub : (b.choose 2:ℝ)≤((v.choose 2/10).choose 2:ℝ) := by exact_mod_cast Nat.choose_le_choose 2 le
  simp only [mul_zero,add_zero]
  calc
    _ ≤ ((v-1:ℕ):ℝ)*(((v.choose 2/10).choose 2:ℝ)*(1/((v-5).choose 5:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ub (by positivity)) (by positivity)
    _ < _ := by interval_cases v <;> norm_num [Nat.choose]

#print axioms small_five_packing_budget

#print axioms cast_choose_five
#print axioms five_packing_budget
end Erdos722.RegularPacking
