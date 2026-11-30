import Mathlib.Tactic

namespace Erdos722.RegularPacking

private theorem choose_cast_step (n j : ℕ) (hj : j≤n) :
    (n.choose (j+1) : ℝ) = (n.choose j : ℝ)*((n:ℝ)-j)/(j+1) := by
  apply (eq_div_iff (by positivity : (j:ℝ)+1≠0)).2
  have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj] using eq

noncomputable def pairedRatio (n j : ℕ) : ℝ := (n.choose j:ℝ)/((2*n).choose (2*j):ℝ)

theorem paired_ratio_step {n j : ℕ} (room : 2*(j+1)≤n) :
    pairedRatio n (j+1) ≤ pairedRatio n j := by
  have hnj : (j:ℝ)<n := by exact_mod_cast (by omega : j<n)
  have hroom : 2*((j:ℝ)+1)≤n := by exact_mod_cast room
  have hd : 0<(2*(n:ℝ)-2*j-1) := by linarith
  have dpos : 0<(((2*n).choose (2*j):ℕ):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2*j≤2*n)
  have h : pairedRatio n (j+1)=pairedRatio n j*((2*(j:ℝ)+1)/(2*n-2*j-1)) := by
    unfold pairedRatio
    rw [show 2*(j+1)=2*j+1+1 by omega,choose_cast_step n j (by omega),
      choose_cast_step (2*n) (2*j+1) (by omega),choose_cast_step (2*n) (2*j) (by omega)]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have h0 : (n:ℝ)-j≠0 := by linarith
    have h1 : 2*(n:ℝ)-2*j≠0 := by linarith
    have h2 : 2*(n:ℝ)-(2*j+1)≠0 := by linarith
    field_simp [h0,h1,h2,hd.ne',dpos.ne']
    ring
  rw [h]
  apply mul_le_of_le_one_right (by unfold pairedRatio; positivity)
  exact (div_le_one hd).2 (by linarith)

theorem paired_ratio_le_three {n j : ℕ} (three : 3≤j) (room : 2*j≤n) :
    pairedRatio n j ≤ pairedRatio n 3 := by
  revert room
  induction j, three using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j hj ih =>
    intro room
    exact (paired_ratio_step room).trans (ih (by omega))

theorem paired_ratio_three {n : ℕ} (room : 3≤n) :
    pairedRatio n 3 = 15 / ((2*(n:ℝ)-1)*(2*n-3)*(2*n-5)) := by
  unfold pairedRatio
  rw [show 2*3=6 by decide]
  have hn : (3:ℝ)≤n := by exact_mod_cast room
  have hd : 0<(((2*n).choose 6:ℕ):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 6≤2*n)
  have hden : 0<(2*(n:ℝ)-1)*(2*n-3)*(2*n-5) := by
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  apply (div_eq_div_iff hd.ne' hden.ne').2
  rw [choose_cast_step (2*n) 5 (by omega),choose_cast_step (2*n) 4 (by omega),
    choose_cast_step (2*n) 3 (by omega),choose_cast_step (2*n) 2 (by omega),
    choose_cast_step (2*n) 1 (by omega),choose_cast_step (2*n) 0 (by omega),
    choose_cast_step n 2 (by omega),choose_cast_step n 1 (by omega),
    choose_cast_step n 0 (by omega)]
  norm_num only [Nat.choose_zero_right,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,Nat.cast_mul,sub_zero]
  ring

#print axioms paired_ratio_le_three
#print axioms paired_ratio_three

#print axioms paired_ratio_step
end Erdos722.RegularPacking
