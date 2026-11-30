import Erdos478SparseMomentMatrix
import Erdos478MultivariateWeightHeight

/-! Treating the integer row weights as independent variables bounds the house of the moment determinant. -/
namespace Erdos478.SparseCoordinates
open Finset NumberField QuadraticPencils ProjectiveErasures
noncomputable section

def weightWitness {K : Type*} [Field K] {t s : ℕ} (e : Fin t → ℕ) (z : Fin t → Fin s → K) :
    MvPolynomial (Fin t × Fin s) K :=
  Matrix.det (fun (i j : Fin t) => ∑ l : Fin s,MvPolynomial.X (i,l)*MvPolynomial.C ((z i l)^(e j)))

theorem eval_weightWitness {K : Type*} [Field K] {t s : ℕ} (e : Fin t → ℕ)
    (z : Fin t → Fin s → K) (a : Fin t → Fin s → ℤ) :
    MvPolynomial.eval (fun ij : Fin t × Fin s => (a ij.1 ij.2:K)) (weightWitness e z)=
      (momentMatrix e a z).det := by
  let v := MvPolynomial.eval (fun ij : Fin t × Fin s => (a ij.1 ij.2:K))
  let A : Matrix (Fin t) (Fin t) (MvPolynomial (Fin t × Fin s) K) := fun i j =>
    ∑ l : Fin s,MvPolynomial.X (i,l)*MvPolynomial.C ((z i l)^(e j))
  change v A.det=_
  refine (v.map_det A).trans (congrArg Matrix.det ?_)

  ext i j
  change MvPolynomial.eval _ (∑ l : Fin s,MvPolynomial.X (i,l)*MvPolynomial.C ((z i l)^(e j)))=_
  simp [momentMatrix,moment]

theorem determinant_house_bits {K : Type*} [Field K] [NumberField K] {t s : ℕ}
    (e : Fin t → ℕ) (z : Fin t → Fin s → K) : ∃ b : ℕ,∀ B (a : Fin t → Fin s → ℤ),
      (∀ i j,(a i j).natAbs≤B) → house (momentMatrix e a z).det≤(2:ℝ)^(b*(B+1)) := by
  obtain ⟨b,h⟩ := polynomial_house_bits (weightWitness e z)
  refine ⟨b,fun B a ha => ?_⟩
  rw [←eval_weightWitness]
  exact h B (fun ij => a ij.1 ij.2) (fun ij => ha _ _)

#print axioms eval_weightWitness
#print axioms determinant_house_bits
end
end Erdos478.SparseCoordinates
