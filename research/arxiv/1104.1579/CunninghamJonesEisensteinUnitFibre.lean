import Mathlib
/-! The scaled reciprocal of the zero-parameter fibre in Jones's Conjecture 4.1. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial
open scoped Polynomial

noncomputable def fibre : ℕ → ℤ[X]
  | 0 => 1
  | j+1 => X*fibre j+C (3*2^j)

@[simp] theorem fibre_zero : fibre 0=1 := rfl
@[simp] theorem fibre_succ (j : ℕ) : fibre (j+1)=X*fibre j+C (3*2^j) := rfl

theorem fibre_shape (j : ℕ) : (fibre j).natDegree=j ∧ (fibre j).Monic := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prod := (monic_X (R:=ℤ)).mul ih.2
    have deg : (X*fibre j).natDegree=j+1 := by
      rw [natDegree_mul X_ne_zero ih.2.ne_zero,natDegree_X,ih.1,Nat.add_comm]
    have pos : 0<(X*fibre j).degree:=natDegree_pos_iff_degree_pos.mp (by omega)
    have lt : (C (3*2^j:ℤ)).degree < (X*fibre j).degree := degree_C_le.trans_lt pos
    exact ⟨by rw [fibre_succ,natDegree_add_C,deg],by
      rw [fibre_succ,Monic,add_comm,leadingCoeff_add_of_degree_lt lt];exact prod⟩

theorem fibre_coeff_low (j i : ℕ) (hi : i<j) : (fibre j).coeff i=3*2^(j-1-i) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero => simp only [fibre_succ,coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add,Nat.add_sub_cancel,Nat.sub_zero]
    | succ i =>
      rw [fibre_succ,coeff_add,coeff_X_mul,coeff_C_of_ne_zero (Nat.succ_ne_zero _),add_zero,
        ih i (by omega)]
      congr 2
      omega

theorem fibre_irreducible (j : ℕ) (hj : 0<j) :
    Irreducible ((fibre j).map (Int.castRingHom ℚ)) := by
  let P:=Ideal.span ({(3:ℤ)}:Set ℤ)
  have hp : P.IsPrime:=Ideal.span_singleton_prime (by decide : (3:ℤ)≠0) |>.mpr (by norm_num)
  obtain ⟨deg,mon⟩:=fibre_shape j
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply IsEisensteinAt.irreducible (𝓟:=P) _ hp mon.isPrimitive (by omega)
  apply mon.isEisensteinAt_of_mem_of_notMem hp.ne_top
  · intro i hi
    rw [fibre_coeff_low j i (by omega),Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · rw [fibre_coeff_low j 0 hj,Nat.sub_zero]
    change 3*2^(j-1) ∉ (Ideal.span ({(3:ℤ)}:Set ℤ))^2
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    have h : ¬(3:ℤ)∣2^(j-1) := by
      exact mt ((by norm_num : Prime (3:ℤ)).dvd_of_dvd_pow) (by decide)
    intro hd
    apply h
    exact (mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp (by simpa [pow_two] using hd)

#print axioms fibre_irreducible
end CunninghamChain.JonesUnitEquations
