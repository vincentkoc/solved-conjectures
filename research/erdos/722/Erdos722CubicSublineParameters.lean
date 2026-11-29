import Erdos722SublineRefinementModels
import Erdos722RefinementExponentialFamilies

/-! # Exact counts in a two-level five-point subline construction with cubic outer order -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem size_three {q : ℕ} (hq : 1≤q) :
    (((q+1).choose 3:ℕ):ℝ)*6=(q:ℝ)^3-q := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose (q+1) 3
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one] at eq
  norm_num [Nat.factorial] at eq
  have h : ((q+1-2:ℕ):ℝ)=(q:ℝ)-1 := by rw [Nat.cast_sub (by omega)];push_cast;ring
  have c : ((q+1-2:ℕ):ℝ)*((q+1-1:ℕ):ℝ)*((q+1:ℕ):ℝ) = 6*(((q+1).choose 3:ℕ):ℝ) := by
    exact_mod_cast (by simpa only [mul_assoc,Nat.add_sub_cancel] using eq : (q+1-2)*(q+1-1)*(q+1)=6*(q+1).choose 3)
  rw [h] at c
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at c
  linarith only [c]

theorem cubic_master_count {q : ℕ} (hq : 4≤q) (M : Model (Fin (q^3+1)) 3 5 (q+1)) :
    M.master.card=q^6+q^4+q^2 := by
  have count := design_size M.design
  rw [Fintype.card_fin] at count
  have eq : (M.master.card:ℝ)*((q+1).choose 3:ℕ)=((q^3+1).choose 3:ℕ) := by exact_mod_cast count
  have a := size_three (q:=q) (by omega)
  have hq' : 1≤q^3 := Nat.one_le_pow _ _ (by omega)
  have b := size_three hq'
  push_cast at b
  have diff : ((q:ℝ)^3-q)*(M.master.card:ℝ)=(q:ℝ)^9-(q:ℝ)^3 := by
    rw [←a,mul_right_comm, mul_comm (((q+1).choose 3:ℕ):ℝ),eq]
    linarith only [b]
  have pos : 0<(q:ℝ)^3-q := by
    have t : (4:ℝ)≤q := by exact_mod_cast hq
    nlinarith only [t,mul_nonneg (show (0:ℝ)≤q from Nat.cast_nonneg _)
      (show (0:ℝ)≤(q:ℝ)^2-1 by nlinarith only [t,sq_nonneg ((q:ℝ)-2)])]
  have closed : (M.master.card:ℝ)=(q:ℝ)^6+(q:ℝ)^4+(q:ℝ)^2 := by
    apply (mul_right_injective₀ pos.ne')
    change ((q:ℝ)^3-q)*M.master.card=((q:ℝ)^3-q)*_
    rw [diff]
    ring
  exact_mod_cast closed

theorem moving_density {q : ℕ} (hq : 4≤q) (M : Model (Fin (q^3+1)) 3 5 (q+1)) :
    M.fraction=2/(((q:ℝ)-2)*((q:ℝ)-3)) := by
  rw [M.fraction_eq (by omega),threshold,show q+1-3=q-2 by omega,show 5-3=2 by decide]
  have p : 0<((q-2).choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2≤q-2)
  have q' : (4:ℝ)≤q := by exact_mod_cast hq
  have den : 0<((q:ℝ)-2)*((q:ℝ)-3) := mul_pos (by linarith) (by linarith)
  rw [div_eq_div_iff p.ne' den.ne',one_mul]
  have two := Nat.descFactorial_eq_factorial_mul_choose (q-2) 2
  norm_num [Nat.descFactorial_succ,Nat.factorial] at two
  have cc : ((q-3:ℕ):ℝ)*((q-2:ℕ):ℝ)=2*((q-2).choose 2:ℝ) := by
    exact_mod_cast (by simpa only [Nat.sub_sub] using two : (q-3)*(q-2)=2*(q-2).choose 2)
  rw [Nat.cast_sub (by omega : 3≤q),Nat.cast_sub (by omega : 2≤q)] at cc
  push_cast at cc
  linarith only [cc]

#print axioms cubic_master_count
#print axioms moving_density
end
end Erdos722.BlockRefinements
