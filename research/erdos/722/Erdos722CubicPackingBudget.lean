import Erdos722MovingGapParameters
import Erdos722CubicSublineParameters

/-! # Paying for every point permutation in the cubic subline family -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem density_bounds {q : ℕ} (hq : 6≤q) (M : Model (Fin (q^3+1)) 3 5 (q+1)) :
    2/(q:ℝ)^2≤M.fraction ∧ M.fraction≤1/3 := by
  rw [moving_density (by omega) M]
  have p : (6:ℝ)≤q := by exact_mod_cast hq
  have a : 0<(q:ℝ)-2 := by linarith
  have b : 0<(q:ℝ)-3 := by linarith
  constructor
  · apply div_le_div_of_nonneg_left (by norm_num) (mul_pos a b)
    nlinarith only [p]
  · apply (div_le_iff₀ (mul_pos a b)).mpr
    have h := mul_le_mul (by linarith : (4:ℝ)≤q-2) (by linarith : (3:ℝ)≤q-3)
      (by norm_num : (0:ℝ)≤3) a.le
    linarith only [h]

theorem permutation_exponent {d q : ℕ} (hd : 1≤d) (hq : 1≤q) :
    d*q^3+(6*d+1)*(q^3+1)≤15*d*q^3 := by
  have qp : 1≤q^3 := Nat.one_le_pow _ _ hq
  have a : 6*d+1≤7*d := by omega
  have b : q^3+1≤2*q^3 := by omega
  have h := Nat.mul_le_mul a b
  nlinarith only [h]

theorem cubic_budget (d : ℕ) (hd : 3≤d)
    (M : Model (Fin ((4^d)^3+1)) 3 5 (4^d+1)) :
    ((d*(4^d)^3+(6*d+1)*((4^d)^3+1):ℕ):ℝ)*log 2 ≤
      M.fraction*(gapParameter d)^2/2*M.master.card := by
  let q : ℕ := 4^d
  have hq : 6≤q := by have h := sixteen_le_power d hd;change 6≤4^d;omega
  have pq : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have per := permutation_exponent (d:=d) (q:=q) (by omega) (by omega)
  have nat : ((d*q^3+(6*d+1)*(q^3+1):ℕ):ℝ)≤15*(d:ℝ)*(q:ℝ)^3 := by exact_mod_cast per
  have lower := (density_bounds hq M).1
  have nf : 0≤M.fraction := (by positivity : (0:ℝ)≤2/(q:ℝ)^2).trans lower
  have size := cubic_master_count (by omega : 4≤q) M
  have sj : (q:ℝ)^6≤(M.master.card:ℝ) := by
    exact_mod_cast (show q^6≤M.master.card by rw [size];omega)
  have gap : gapParameter d^2=16*(d:ℝ)/q := by simpa [q] using gap_sq d
  have lp := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ltwo : log 2≤1 := by linarith
  calc
    _ ≤ ((d*q^3+(6*d+1)*(q^3+1):ℕ):ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) ltwo
    _ ≤ 15*(d:ℝ)*(q:ℝ)^3 := nat
    _ ≤ 16*(d:ℝ)*(q:ℝ)^3 := by gcongr;norm_num
    _ = (2/(q:ℝ)^2)*(gapParameter d)^2/2*(q:ℝ)^6 := by rw [gap];field_simp
    _ ≤ _ := by gcongr

#print axioms cubic_budget
end
end Erdos722.BlockRefinements
