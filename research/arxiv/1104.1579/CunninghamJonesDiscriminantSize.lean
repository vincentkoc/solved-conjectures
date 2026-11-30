import CunninghamJonesLimitingDiscriminant

/-! An explicit uniform precision bound and exact parity at odd degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

private theorem entry_bounds {j : ℕ} (hj : 0<j) (i : ℕ) :
    |(limitForm j).coeff i|≤3*((j:ℤ)+1) ∧ |(limitSlope j).coeff i|≤3*((j:ℤ)+1) := by
  simp only [limitForm,limitSlope,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_one]
  split_ifs <;> simp_all [abs_of_nonneg (by positivity : 0≤(j:ℤ)+1)] <;> omega

theorem det_size {j : ℕ} (hj : 0<j) :
    (limitDiscriminant j).natAbs ≤ (2*j+1).factorial*(3*(j+1))^(2*j+1) := by
  let M := (limitForm j).sylvester (limitSlope j) (j+1) j
  have entries (i k : Fin ((j+1)+j)) :
      (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) (M i k) ≤ 3*((j:ℤ)+1) := by
    change |M i k|≤_
    induction k using Fin.addCases with
    | left k =>
      simp only [M,sylvester,Matrix.of_apply,Fin.addCases_left]
      split_ifs
      · exact (entry_bounds hj _).2
      · simp;omega
    | right k =>
      simp only [M,sylvester,Matrix.of_apply,Fin.addCases_right]
      split_ifs
      · exact (entry_bounds hj _).1
      · simp;omega
  have bd := Matrix.det_le entries
  change |M.det|≤_ at bd
  simp only [Fintype.card_fin,nsmul_eq_mul] at bd
  have eq : j+1+j=2*j+1 := by omega
  conv_rhs at bd => rw [eq]
  have val : ((limitDiscriminant j).natAbs:ℤ)=|M.det| := Int.natCast_natAbs _
  exact_mod_cast (val.trans_le bd)

def precision (j : ℕ) := (2*j+1)*(2*(Nat.log 2 (3*(j+1))+1))+1

theorem sufficient_precision {j : ℕ} (hj : 0<j) :
    ¬(2:ℤ)^(precision j)∣limitDiscriminant j := by
  let n := 2*j+1
  let b := 3*(j+1)
  let l := Nat.log 2 b+1
  have nb : n≤b := by dsimp [n,b];omega
  have bound : b≤2^l := (Nat.lt_pow_succ_log_self (by decide : 1<2) b).le
  have a : n.factorial≤b^n := n.factorial_le_pow.trans (Nat.pow_le_pow_left nb _)
  have p : b^n*b^n≤2^(n*(2*l)) := by
    have z := Nat.pow_le_pow_left bound n
    have w := Nat.mul_le_mul z z
    simpa only [← pow_mul,← pow_add,show l*n+l*n=n*(2*l) by ring] using w
  have cap := (det_size hj).trans ((Nat.mul_le_mul_right (b^n) a).trans p)
  intro div
  have d := Int.natAbs_dvd_natAbs.mpr div
  rw [Int.natAbs_pow] at d
  have small : 2^(precision j) ≤ (limitDiscriminant j).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (discriminant_ne_zero hj)) d
  have strict : 2^(n*(2*l)) < 2^(precision j) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact (not_lt_of_ge (small.trans cap)) strict

theorem odd_precision {j : ℕ} (odd : Odd j) : ¬(2:ℤ)^1∣limitDiscriminant j := by
  let f := Int.castRingHom (ZMod 2)
  have parity : (j:ZMod 2)+1=0 := by
    obtain ⟨k,rfl⟩ := odd
    push_cast
    have zero : (2:ZMod 2)=0 := by decide
    linear_combination ((k:ZMod 2)+1)*zero
  have zc : f (3*((j:ℤ)+1))=0 := by simp [f,parity]
  have slope : (limitSlope j).map f=1 := by
    simp only [limitSlope,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,zc,C_0,zero_mul,
      Polynomial.map_one,zero_sub]
    simpa only [map_neg,C_1] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (by decide : -(1:ZMod 2)=1)
  have hj : j≠0 := by intro eq;simp [eq] at odd
  have coeff : ((limitForm j).map f).coeff (j+1)=1 := by
    simp [limitForm,f,coeff_sub,coeff_X_pow,coeff_X,hj]
    decide
  intro div
  have z : f (limitDiscriminant j)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using div)
  unfold limitDiscriminant at z
  rw [← resultant_map_map,slope,resultant_one_right,coeff,one_pow] at z
  exact one_ne_zero z

#print axioms det_size
#print axioms sufficient_precision
#print axioms odd_precision
end CunninghamChain.JonesFactorCounting
