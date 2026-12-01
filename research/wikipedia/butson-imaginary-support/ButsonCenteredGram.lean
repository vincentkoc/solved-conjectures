import FormalConjectures.Wikipedia.ButsonHadamardMatrix
import ButsonCenteredPhases

/-! Subtracting a reference row after column normalization fixes the full centered Gram matrix. -/

set_option pp.fullNames true

open Finset Complex Matrix

namespace ButsonHadamardMatrix.ImaginarySupport

noncomputable def based {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r i j : Fin n) : ℂ :=
  M i j * star (M r j)

theorem root_norm {z : ℂ} (h : z^4=1) : z*star z=1 := by
  rcases fourth_values h with rfl|rfl|rfl|rfl <;> norm_num [Complex.star_def]

theorem based_root {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (r i j : Fin n) : based M r i j ^ 4=1 := by
  simp only [based,mul_pow,←star_pow,hm.2.1,star_one,mul_one]

private theorem row_dot {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (i k : Fin n) :
    ∑ j, M i j*star (M k j) = (if i=k then (n:ℂ) else 0) := by
  have h := congr_fun (congr_fun hm.2.2 i) k
  by_cases e : i=k
  · subst k; simpa [Matrix.mul_apply,Matrix.conjTranspose_apply] using h
  · simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,e] using h

private theorem based_dot {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (r i k : Fin n) :
    ∑ j, based M r i j*star (based M r k j) = (if i=k then (n:ℂ) else 0) := by
  rw [←row_dot hm]
  apply sum_congr rfl
  intro j _
  simp only [based,star_mul,star_star]
  calc
    _ = (M i j*star (M k j))*(M r j*star (M r j)) := by ring
    _ = _ := by rw [root_norm (hm.2.1 r j),mul_one]

/-- With reference phases removed, two non-reference centered rows have product sum n,
or 2n when their indices coincide. -/
theorem centered_gram {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (r i k : Fin n) (hi : i≠r) (hk : k≠r) :
    ∑ j, (based M r i j-1)*star (based M r k j-1) = (if i=k then (n:ℂ) else 0) + n := by
  have bi : ∑ j, based M r i j=0 := by simpa [based,hi] using row_dot hm i r
  have bk : ∑ j, star (based M r k j)=0 := by
    simpa only [star_sum,star_zero] using congrArg star (show ∑ j, based M r k j=0 by simpa [based,hk] using row_dot hm k r)
  simp only [star_sub,star_one,sub_mul,mul_sub,one_mul,mul_one,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,based_dot hm,bi,bk]
  ring

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.centered_gram
