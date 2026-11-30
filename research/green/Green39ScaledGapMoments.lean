import Green39LocalObstructionMoments

/-! # Scaling the spacing-moment error in the critical window -/

open Finset Real Green39TrimmedTupleBounds Green39HoleGapMarginal Green39GapKeyNeighborhoods
open Green39UniformSpacingApproximation Green39LocalObstructionMoments

namespace Green39ScaledGapMoments

theorem tail_upper {k n v : ℕ} (kp : 0 < k) (room : v < n) :
    (tail k n v:ℝ)/(tail k n 0:ℝ) ≤ decay k n ^ v := by
  rw [Green39SpacingBoxes.tail_ratio kp room.le]
  have h := (Green39SpacingAvoidanceSandwich.sandwich (N:=k+n-1) (k:=k-1) (v:=v) (by omega)).2
  rw [decay,←exp_nat_mul]
  convert h using 2
  ring

theorem count_errors (k n m t j : ℕ) :
    ((k.choose j:ℝ)*err k n m t j) ≤
      3^j*((k:ℝ)*decay k n^(m-1))^j*penalty (k+n-1) (k-1) (j*(m+t)) := by
  have nn : 0 ≤ err k n m t j := by dsimp [err,decay,penalty]; positivity
  have ch : (k.choose j:ℝ) ≤ (k:ℝ)^j := by exact_mod_cast Nat.choose_le_pow k j
  apply (mul_le_mul_of_nonneg_right ch nn).trans_eq
  rw [err,mul_pow,Nat.mul_comm j (m-1),pow_mul]
  ring

theorem count_neighbors {k j : ℕ} (positive : 0 < k) (x : ℝ) (nn : 0 ≤ x) :
    (allowance k j:ℝ)*x^j ≤ (2/(k:ℝ))*((k:ℝ)*x)^j := by
  by_cases sz : 2 ≤ j
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le sz
    have ch : ((k-2).choose b:ℝ) ≤ (k:ℝ)^b := by
      exact_mod_cast (Nat.choose_le_pow (k-2) b).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have kp : (k:ℝ)≠0 := by exact_mod_cast positive.ne'
    simp only [allowance,sz,if_true,Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 2*(k:ℝ)*(k:ℝ)^b*x^(2+b) := by gcongr
      _ = _ := by rw [mul_pow,pow_add]; field_simp; ring
  · simp only [allowance,sz,if_false,Nat.cast_zero,zero_mul]
    positivity

theorem count_touch {k n m t j : ℕ} (kp : 0 < k) (inside : t < m)
    (room : (j+2)*(m+t) < n) :
    (k.choose j:ℝ) * ((j:ℝ)*adjacent k n m t j/(tail k n 0:ℝ)) ≤
      (j:ℝ)*(4*2^(j-1))*((k:ℝ)*decay k n^(m-1))^j*decay k n^(m-t-1) := by
  cases j with
  | zero => simp
  | succ j =>
    let v := 2*m-t-2+j*(m-1)
    have split : v=(m-1)*(j+1)+(m-t-1) := by
      dsimp [v]
      rw [Nat.mul_succ,Nat.mul_comm (m-1) j]
      omega
    have fit : v<n := by
      have base : j*(m-1) ≤ j*(m+t) := Nat.mul_le_mul_left j (by omega)
      dsimp [v]
      rw [show (j+1+2)*(m+t)=j*(m+t)+3*(m+t) by ring] at room
      omega
    have h := tail_upper kp fit
    have ch : (k.choose (j+1):ℝ) ≤ (k:ℝ)^(j+1) := by exact_mod_cast Nat.choose_le_pow k (j+1)
    let C : ℝ := (j+1:ℕ)*(4*2^j:ℕ)
    have posC : 0 ≤ C := by dsimp [C]; positivity
    have nt : 0 ≤ (tail k n v:ℝ)/(tail k n 0:ℝ) := by positivity
    calc
      _ = (k.choose (j+1):ℝ)*C*((tail k n v:ℝ)/(tail k n 0:ℝ)) := by
        dsimp [C,v,adjacent]
        push_cast
        ring
      _ ≤ (k:ℝ)^(j+1)*C*decay k n^v :=
        mul_le_mul (mul_le_mul_of_nonneg_right ch posC) h nt (by positivity)
      _ = _ := by
        rw [split,pow_add (decay k n),pow_mul (decay k n),mul_pow]
        dsimp [C]
        push_cast
        ring

#print axioms tail_upper
#print axioms count_errors
#print axioms count_neighbors
#print axioms count_touch

end Green39ScaledGapMoments
