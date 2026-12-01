import Mathlib

/-! Quadratic regularization of a Hermitian tangent with zero kernel compression. -/

namespace Green38MarginalThetaPerturbation

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tangent_factor (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (H : Matrix ι ι ℂ)
    (hh : H.IsHermitian) (hz : ∀ i j, d i = 0 → d j = 0 → H i j = 0) :
    ∃ R : Matrix ι ι ℂ, R.IsHermitian ∧
      H = diagonal (fun i => (d i : ℂ)) * R + R * diagonal (fun i => (d i : ℂ)) := by
  let R : Matrix ι ι ℂ := fun i j => H i j / ((d i + d j : ℝ) : ℂ)
  refine ⟨R,IsHermitian.ext fun i j => ?_,?_⟩
  · dsimp [R]
    rw [map_div₀, Complex.conj_ofReal, add_comm (d j)]
    exact congrArg (· / ((d i + d j : ℝ):ℂ)) (hh.apply i j)
  · ext i j
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    dsimp only [R]
    by_cases hs : d i + d j = 0
    · rw [hz i j (by linarith [hd i, hd j]) (by linarith [hd i, hd j])]
      simp
    · have hc : ((d i + d j : ℝ):ℂ) ≠ 0 := by exact_mod_cast hs
      field_simp
      push_cast
      ring

theorem scalar_majorant (B : Matrix ι ι ℂ) (hb : B.IsHermitian) :
    ∃ C : ℝ, 0 ≤ C ∧ (C • (1 : Matrix ι ι ℂ) - B).PosSemidef := by
  refine ⟨‖B‖,norm_nonneg _,?_⟩
  have h := IsSelfAdjoint.le_algebraMap_norm_self (Matrix.isHermitian_iff_isSelfAdjoint.mp hb)
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact Matrix.le_iff.mp h

theorem regularize (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (H B : Matrix ι ι ℂ)
    (hh : H.IsHermitian) (hb : B.IsHermitian)
    (hz : ∀ i j, d i = 0 → d j = 0 → H i j = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      (diagonal (fun i => (d i : ℂ)) + t • H +
        t^2 • (C • (1 : Matrix ι ι ℂ) - B)).PosSemidef := by
  let D := diagonal (fun i => (d i : ℂ))
  have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hd i
  obtain ⟨R,hR,h⟩ := tangent_factor d hd H hh hz
  change H = D*R + R*D at h
  obtain ⟨C,hC,hM⟩ := scalar_majorant (Rᴴ*D*R+B)
    ((hD.conjTranspose_mul_mul_same R).isHermitian.add hb)
  refine ⟨C,hC,fun t => ?_⟩
  have hl := hD.conjTranspose_mul_mul_same (1+t • R)
  have hs := hM.smul (sq_nonneg t)
  convert hl.add hs using 1
  rw [h, conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
    hR.eq]
  simp only [add_mul,mul_add,one_mul,mul_one,smul_add,smul_sub,smul_mul_assoc,mul_smul_comm,
    smul_smul, ← sq]
  abel

end Green38MarginalThetaPerturbation
