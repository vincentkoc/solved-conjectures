import ButsonSparseIncidence

/-! The unnormalized imaginary supports themselves form a binary orthogonal matrix at low weight. -/

set_option pp.fullNames true

open Finset Matrix
namespace ButsonHadamardMatrix.ImaginarySupport

theorem single_mask {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {i c : Fin n}
    (h : entries M i={c}) (j : Fin n) :
    mask (M i j)=(if j=c then (1:ZMod 2) else 0) := by simp only [entry_mask,h,mem_singleton]

private theorem raw_gram_at_isolated {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) {r c : Fin n}
    (row : entries M r={c}) (col : entries M.conjTranspose c={r}) (i k : Fin n) :
    ∑ j, mask (M i j)*mask (M k j)=(if i=k then (1:ZMod 2) else 0) := by
  classical
  have column (i : Fin n) : mask (M i c)=(if i=r then (1:ZMod 2) else 0) := by
    simp only [entry_mask,←adjoint_entries M c i,col,mem_singleton]
  by_cases ih : i=r
  · subst i; simp_rw [single_mask row,ite_mul,one_mul,zero_mul]
    simp [column,eq_comm]
  by_cases kh : k=r
  · subst k; simp_rw [single_mask row,mul_ite,mul_one,mul_zero]
    simp [column]
  have g := binary_gram hm hn r i k ih kh
  simp_rw [single_mask row,add_mul,mul_add,Finset.sum_add_distrib] at g
  simp [mul_ite,ite_mul,column,ih,kh] at g
  by_cases e : i=k
  · simp [e] at g ⊢
    simpa using eq_neg_of_add_eq_zero_left g
  · simp [e] at g ⊢
    exact g

theorem raw_gram {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n)
    (low : imaginaryCount M<2*(n-1)) (i k : Fin n) :
    ∑ j, mask (M i j)*mask (M k j)=(if i=k then (1:ZMod 2) else 0) := by
  obtain ⟨r,c,hr,hc⟩ := isolated_entry hm hn big low
  exact raw_gram_at_isolated hm hn hr hc i k

/-- Every row containing just one imaginary entry occupies a column containing
just that entry. Thus removing such pairs preserves all remaining incidences. -/
theorem isolated_of_single {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n)
    (low : imaginaryCount M<2*(n-1)) {i c : Fin n} (h : entries M i={c}) :
    entries M.conjTranspose c={i} := by
  ext k
  rw [adjoint_entries,mem_singleton]
  by_cases e : i=k
  · subst k; simp [h]
  have q := raw_gram hm hn big low i k
  simp_rw [single_mask h,ite_mul,one_mul,zero_mul] at q
  simp [e,entry_mask] at q
  simp [Ne.symm e,q]

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.raw_gram
#print axioms ButsonHadamardMatrix.ImaginarySupport.isolated_of_single
