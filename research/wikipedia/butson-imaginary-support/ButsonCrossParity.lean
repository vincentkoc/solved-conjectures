import ButsonBinaryGram

/-! Binary row and column dephasing preserves the nonsingular pairings. -/

set_option pp.fullNames true

open Finset Matrix
namespace ButsonHadamardMatrix.ImaginarySupport

noncomputable def diff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r i j : Fin n) : ZMod 2 :=
  mask (M i j)+mask (M r j)

noncomputable def crossMask {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r c i j : Fin n) : ZMod 2 :=
  diff M r i j + diff M r i c

private theorem cancel (x : ZMod 2) : x+x=0 := by revert x; decide

private theorem idempotent (x : ZMod 2) : x*x=x := by revert x; decide

theorem cross_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r c i : Fin n) :
    crossMask M r c i c=0 := cancel _

theorem cross_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r c j : Fin n) :
    crossMask M r c r j=0 := by simp [crossMask,diff,cancel]

private theorem even_diff {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (r i : Fin n) :
    ∑ j, diff M r i j=0 := by
  by_cases eqn : i=r
  · subst i; simp [diff,cancel]
  · simpa [diff,idempotent] using binary_gram hm hn r i i eqn eqn

theorem even_cross {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (r c i : Fin n) :
    ∑ j, crossMask M r c i j=0 := by
  simp only [crossMask,sum_add_distrib,even_diff hm hn,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have e : (n:ZMod 2)=0 := by rw [hn]; push_cast; simp [show (4:ZMod 2)=0 by decide,show (2:ZMod 2)=0 by decide]
  simp [e]

/-- Choose any reference row and column. The dephased parity matrix has Gram
entries one off the diagonal and zero on it, after discarding the reference row. -/
theorem cross_gram {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (r c i k : Fin n) (hi : i≠r) (hk : k≠r) :
    ∑ j, crossMask M r c i j*crossMask M r c k j = if i=k then (0:ZMod 2) else 1 := by
  have gram := binary_gram hm hn r i k hi hk
  change ∑ j, diff M r i j*diff M r k j = _ at gram
  simp only [crossMask,add_mul,mul_add,sum_add_distrib,←sum_mul,←mul_sum,even_diff hm hn,
    gram,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,zero_mul,add_zero,zero_add]
  have e : (n:ZMod 2)=0 := by rw [hn]; push_cast; simp [show (2:ZMod 2)=0 by decide,show (4:ZMod 2)=0 by decide]
  simp [e]

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.cross_gram
