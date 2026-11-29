import ThetaHardyProfileBoundaryValues
import ThetaHardyDirichletProfile
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! The odd harmonic center is the principal L-function modulo two, with residue one half. -/
noncomputable section
open Filter Topology Complex
namespace Arxiv.«2501.03234».ThetaHardyDiagonalContinuation
open DirichletCharacter ThetaHardyPowerReflection

abbrev diagonal := LFunctionTrivChar 2

theorem positive_degree {d : ℝ} (hd : 0 < d) : diagonal (1+(d:ℂ))=(center d:ℝ) := by
  rw [diagonal,LFunctionTrivChar,LFunction_eq_LSeries _ (by simpa using hd),LSeries,center_odd hd,
    Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · subst n;simp [LSeries.term]
  rw [LSeries.term_def,if_neg hn]
  by_cases ho : n%2=1
  · have h := (ZMod.isUnit_iff_coprime n 2).mpr ((Nat.odd_iff.mpr ho).coprime_two_right)
    rw [MulChar.one_apply h,if_pos ho,one_div,one_div,Real.inv_rpow (Nat.cast_nonneg n),Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  · have h : ¬IsUnit (n:ZMod 2) := fun H => ho (Nat.odd_iff.mp ((ZMod.isUnit_iff_coprime n 2).mp H).odd_of_right)
    rw [(1:DirichletCharacter ℂ 2).map_nonunit h,zero_div,if_neg ho,Complex.ofReal_zero]

theorem product {s : ℂ} (hs : s≠1) : diagonal s=(1-(2:ℂ)^(-s))*riemannZeta s := by
  rw [diagonal,LFunctionTrivChar_eq_mul_riemannZeta hs]
  norm_num

theorem residue : Tendsto (fun s : ℂ => (s-1)*diagonal s) (𝓝[≠] 1) (𝓝 ((1:ℂ)/2)) := by
  have h := LFunctionTrivChar_residue_one (N:=2)
  norm_num at h ⊢
  exact h

#print axioms positive_degree
#print axioms product
#print axioms residue
end Arxiv.«2501.03234».ThetaHardyDiagonalContinuation
