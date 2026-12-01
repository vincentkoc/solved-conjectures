import Green51RootErrorDescriptions

/-! # The cost of listing candidate roots and edits on the fixed-size omission slice -/

open scoped Pointwise

open Finset Green53BasisHoles
open scoped Classical Pointwise BigOperators

namespace Green51MaskApproximation

private theorem below_half {N j k : ℕ} (within : j ≤ k) (room : 2*k ≤ N) :
    N.choose j ≤ N.choose k := by
  induction k with
  | zero => simp only [Nat.eq_zero_of_le_zero within,le_refl]
  | succ k ih =>
    by_cases eq : j=k+1
    · rw [eq]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem choose_bump (N d e : ℕ) :
    N.choose (d+e) ≤ N.choose d*N^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have a := Nat.le_mul_of_pos_right (N.choose (d+e+1)) (Nat.succ_pos (d+e))
    rw [Nat.choose_succ_right_eq] at a
    calc _ ≤ N.choose (d+e)*(N-(d+e)) := a
         _ ≤ (N.choose d*N^e)*N := Nat.mul_le_mul ih (Nat.sub_le ..)
         _ = _ := by rw [pow_succ];ring

theorem catalogue_choose {N d e j : ℕ} (np : 0 < N) (room : 2*(d+e) < N) (within : j ≤ d+e) :
    N.choose j ≤ (N-1).choose d*N^(e+1) := by
  have den := Nat.choose_mul_succ_eq (N-1) d
  rw [Nat.sub_add_cancel np] at den
  have weighted : N.choose d ≤ (N-1).choose d*N :=
    (Nat.le_mul_of_pos_right _ (show 0 < N-d by omega)).trans_eq den.symm
  calc _ ≤ N.choose (d+e) := below_half within room.le
       _ ≤ N.choose d*N^e := choose_bump N d e
       _ ≤ ((N-1).choose d*N)*N^e := Nat.mul_le_mul_right _ weighted
       _ = _ := by rw [pow_succ];ring

noncomputable def table (n d e h : ℕ) :=
  (∑ j ∈ range (d+e+1),(almost_full n j h).card)*(∑ i ∈ range (e+1),(Fintype.card (Cube n)).choose i)

theorem catalogue_fraction {n d e h : ℕ} {P : ℝ} (non : 0 ≤ P)
    (room : 2*(d+e) < Fintype.card (Cube n))
    (bnd : ∀ j ≤ d+e,((almost_full n j h).card : ℝ) ≤ P*((Fintype.card (Cube n)).choose j : ℝ)) :
    let N := Fintype.card (Cube n)
    (table n d e h : ℝ)/((N-1).choose d : ℝ) ≤
      (d+e+1 : ℕ)*(e+1 : ℕ)*P*(N : ℝ)^(2*e+1) := by
  classical
  let N := Fintype.card (Cube n)
  let U := (N-1).choose d
  have np : 0 < N := Fintype.card_pos
  have den : 0 < (U : ℝ) := by
    change 0 < ((Fintype.card (Cube n)-1).choose d : ℝ)
    exact_mod_cast Nat.choose_pos (show d ≤ Fintype.card (Cube n)-1 by omega)
  have rep (j : ℕ) (hj : j ∈ range (d+e+1)) :
      ((almost_full n j h).card : ℝ) ≤ P*((U : ℝ)*(N : ℝ)^(e+1)) := by
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    apply (bnd j le).trans (mul_le_mul_of_nonneg_left _ non)
    exact_mod_cast catalogue_choose (N := N) np room le
  have roots := sum_le_sum rep
  rw [sum_const,nsmul_eq_mul,card_range] at roots
  have errs : ∑ i ∈ range (e+1),N.choose i ≤ (e+1)*N^e := by
    calc _ ≤ ∑ _i ∈ range (e+1),N^e := sum_le_sum (fun i hi =>
               (Nat.choose_le_pow N i).trans (Nat.pow_le_pow_right np (Nat.le_of_lt_succ (mem_range.mp hi))))
         _ = _ := by simp
  have errR : (∑ i ∈ range (e+1),(N.choose i : ℝ)) ≤ (e+1 : ℕ)*(N : ℝ)^e := by exact_mod_cast errs
  have cnt : (table n d e h : ℝ) ≤
      (∑ j ∈ range (d+e+1),((almost_full n j h).card : ℝ))*
      (∑ i ∈ range (e+1),(N.choose i : ℝ)) := by simp [table,N]
  change _/(U : ℝ) ≤ _
  apply (div_le_iff₀ den).mpr
  calc _ ≤ _ := cnt.trans (mul_le_mul roots errR (by positivity) (by positivity))
       _ = _ := by change _ = ((d+e+1 : ℕ) : ℝ)*(e+1 : ℕ)*P*(N : ℝ)^(2*e+1)*U
                   rw [show 2*e+1=(e+1)+e by omega,pow_add];ring

end Green51MaskApproximation

#print axioms Green51MaskApproximation.catalogue_choose
#print axioms Green51MaskApproximation.catalogue_fraction
