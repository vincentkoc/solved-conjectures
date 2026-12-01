import ButsonBinaryGram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Imaginary row supports have common parity and are pairwise distinct. -/

set_option pp.fullNames true

open Finset Matrix Complex
namespace ButsonHadamardMatrix.ImaginarySupport

noncomputable def entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => (M i j).im≠0

theorem entry_mask {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    mask (M i j)=if j∈entries M i then 1 else 0 := by
  by_cases h : (M i j).im=0 <;> simp [mask,entries,h]

private theorem bit_square (x : ZMod 2) : x*x=x := by revert x; decide

private theorem bit_cancel (x : ZMod 2) : x+x=0 := by revert x; decide

theorem mask_card {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ∑ j, mask (M i j)=((entries M i).card:ZMod 2) := by
  simp_rw [entry_mask]
  simp

theorem same_parity {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (i k : Fin n) :
    ((entries M i).card:ZMod 2)=((entries M k).card:ZMod 2) := by
  by_cases e : i=k
  · rw [e]
  have h := binary_gram hm hn k i i e e
  simp only [bit_square,sum_add_distrib,mask_card] at h
  simpa using eq_neg_of_add_eq_zero_left h

theorem entries_injective {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n) : Function.Injective (entries M) := by
  intro i k eqn
  by_contra ne
  obtain ⟨j,ji,jk⟩ := Fin.exists_ne_and_ne_of_two_lt i k big
  have h := binary_gram hm hn k i j ne jk
  have same (l) : mask (M i l)=mask (M k l) := by rw [entry_mask,entry_mask M k,eqn]
  simp only [same,bit_cancel,zero_mul,sum_const_zero,if_neg ji.symm] at h
  exact zero_ne_one h

/-- The adjoint satisfies the original fourth-root and row orthogonality hypotheses. -/
theorem adjoint_butson {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (np : 0<n) : IsButsonHadamard 4 M.conjTranspose := by
  have nz : (n:ℂ)≠0 := by exact_mod_cast np.ne'
  have inv : ((n:ℂ)⁻¹ • M.conjTranspose)*M=1 := by
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_smul,hm.2.2,smul_smul,inv_mul_cancel₀ nz,one_smul]
  refine ⟨hm.1,fun i j => ?_,?_⟩
  · change star (M j i)^4=1
    rw [←star_pow,hm.2.1,star_one]
  · rw [Matrix.conjTranspose_conjTranspose,←inv,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ nz,one_smul]

theorem adjoint_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j i : Fin n) :
    i ∈ entries M.conjTranspose j ↔ j ∈ entries M i := by
  simp [entries,Matrix.conjTranspose_apply]

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.entries_injective
#print axioms ButsonHadamardMatrix.ImaginarySupport.adjoint_butson
