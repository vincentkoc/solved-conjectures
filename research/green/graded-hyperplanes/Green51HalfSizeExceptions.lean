import Green51GradedHyperplaneExceptions
import Mathlib.Tactic.ComputeDegree

/-! # The two-term count at the maximal feasible outside size -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Green51ProfileLaws Finset Polynomial
open scoped Pointwise Polynomial Classical

theorem upper_coefficients (q : ℕ) :
    (squareP^(2*q)).coeff (4*q)=2^(2*q) ∧ (cubeP^q).coeff (4*q)=2^q := by
  have sd : squareP.natDegree=2 := by unfold squareP; compute_degree!
  have cd : cubeP.natDegree=4 := by unfold cubeP; compute_degree!
  have sc : squareP.leadingCoeff=2 := by
    rw [←coeff_natDegree,sd]; unfold squareP; compute_degree!
  have cc : cubeP.leadingCoeff=2 := by
    rw [←coeff_natDegree,cd]; unfold cubeP; compute_degree!
  have s := coeff_natDegree (p:=squareP^(2*q))
  have c := coeff_natDegree (p:=cubeP^q)
  rw [natDegree_pow,sd,leadingCoeff_pow,sc,show 2*q*2=4*q by omega] at s
  rw [natDegree_pow,cd,leadingCoeff_pow,cc,show q*4=4*q by omega] at c
  exact ⟨s,c⟩

theorem half_size_count {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (q : ℕ) (order : Fintype.card G=8*q) :
    (8*q-1) * 2^(4*q) ≤ (selected G {4*q}).card + (8*q-1).choose 2 * 2^(2*q) ∧
    (selected G {4*q}).card + (8*q-1).choose 2 * 2^(2*q) ≤
      (8*q-1) * 2^(4*q) + (8*q-1).choose 3 * 2^q := by
  have pos : 0<Fintype.card G := Fintype.card_pos
  have ne : 4*q≠0 := by omega
  simpa [upper_coefficients q |>.1,upper_coefficients q |>.2,ne] using
    graded_exception_count q (4*q) order

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.upper_coefficients
#print axioms Green51DirectionProfiles.half_size_count
