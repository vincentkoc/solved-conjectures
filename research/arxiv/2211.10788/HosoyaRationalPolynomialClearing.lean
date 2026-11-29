import Mathlib

/-! One nonzero integer clears the coefficients of an entire recurrence. -/
namespace Arxiv.«2211.10788».HosoyaQuotients
open Finset Polynomial
open scoped nonZeroDivisors
noncomputable section

private theorem clear_one (P : ℚ[X]) :
    ∃ b : ℤ,b≠0 ∧ ∃ Q : ℤ[X],Q.map (Int.castRingHom ℚ) = C (b:ℚ)*P := by
  obtain ⟨b,hb,eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  refine ⟨b,mem_nonZeroDivisors_iff_ne_zero.mp hb,IsLocalization.integerNormalization (nonZeroDivisors ℤ) P,?_⟩
  rw [show algebraMap ℤ ℚ=Int.castRingHom ℚ from Subsingleton.elim _ _] at eq
  simpa only [zsmul_eq_mul,map_intCast] using eq

theorem clear_polynomials (P : ℕ → ℚ[X]) (D : ℕ) : ∃ b : ℤ,b≠0 ∧ ∃ Q : ℕ → ℤ[X],
    ∀ j≤D,(Q j).map (Int.castRingHom ℚ)=C (b:ℚ)*P j := by
  classical
  choose h nz f certified using fun j => clear_one (P j)
  let b := ∏ j∈range (D+1),h j
  have bp : b≠0 := prod_ne_zero_iff.mpr (fun j _ => nz j)
  let q := fun j => ∏ i∈(range (D+1)).erase j,h i
  refine ⟨b,bp,fun j => C (q j)*f j,?_⟩
  intro j hj
  have prod : q j*h j=b := prod_erase_mul _ _ (mem_range.mpr (by omega))
  rw [Polynomial.map_mul,map_C,certified,←mul_assoc,←C_mul]
  congr 2
  change (q j:ℚ)*(h j:ℚ)=(b:ℚ)
  exact_mod_cast prod

theorem eval_clear {P : ℚ[X]} {Q : ℤ[X]} {b : ℤ}
    (eq : Q.map (Int.castRingHom ℚ)=C (b:ℚ)*P) (t : ℕ) :
    ((Q.eval (t:ℤ):ℤ):ℚ)=(b:ℚ)*P.eval (t:ℚ) := by
  have h := congrArg (Polynomial.eval (t:ℚ)) eq
  simp only [eval_mul,eval_C] at h
  rw [←h]
  simp

#print axioms clear_polynomials
#print axioms eval_clear
end
end Arxiv.«2211.10788».HosoyaQuotients
