import MargulisLocalFinitenessCriterion

/-! Forms proportional to integral forms have closed diagonal orbit. -/

open Matrix Set Finset MvPolynomial
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

theorem closed_of_integral_values {n : ℕ} (g : SL(n,ℝ)) (a : ℝ) (ha : a ≠ 0)
    (arith : ∀ z : Fin n → ℤ, ∃ m : ℤ, signedValue g z = a*m) :
    IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n)) := by
  apply closed_of_locally_finite
  intro B
  obtain ⟨N,bound⟩ := exists_nat_gt (B / |a|)
  let box := Finset.Icc (-(N:ℤ)) N
  apply ((box.finite_toSet).image (fun m : ℤ => |a*(m:ℝ)|)).subset
  rintro _ ⟨z,_,rfl,hz⟩
  obtain ⟨m,eq⟩ := arith z
  have v : productValue g z = |a*(m:ℝ)| := by
    rw [← eq,signedValue,abs_prod]; rfl
  have b : |(m:ℝ)| ≤ N := by
    rw [v,abs_mul] at hz
    have hdiv := (le_div_iff₀ (abs_pos.mpr ha)).mpr (show |(m:ℝ)| * |a| ≤ B by linarith only [hz])
    exact hdiv.trans bound.le
  have bi : |m| ≤ (N:ℤ) := by exact_mod_cast b
  exact ⟨m,Finset.mem_Icc.mpr (abs_le.mp bi),v.symm⟩

theorem closed_of_integral_form {n : ℕ} (g : SL(n,ℝ)) (a : ℝ) (ha : a ≠ 0)
    (P : MvPolynomial (Fin n) ℤ)
    (eq : productPolynomial g.val = C a * MvPolynomial.map (Int.castRingHom ℝ) P) :
    IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n)) := by
  apply closed_of_integral_values g a ha
  intro z
  refine ⟨eval z P,?_⟩
  have e := congrArg (eval (castVec z)) eq
  simp only [eval_product,map_mul,eval_C] at e
  rw [signedValue,e]
  congr 1
  exact (MvPolynomial.map_eval (Int.castRingHom ℝ) z P).symm

#print axioms Margulis.ProductMinimum.closed_of_integral_form

end Margulis.ProductMinimum
