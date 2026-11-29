import Green33TernarySquareTrace

/-! An integer-valued parameter on the dual group takes only the
values ±h away from its trivial character once the squares agree. -/
namespace Green33TernaryDeficit
open Finset
open scoped Classical

theorem locked_traces {I:Type} [Fintype I] [DecidableEq I] (trivial:I) (v:I→ℤ) (k q h e:ℤ)
    (card:(Fintype.card I:ℤ)=q) (identity:v trivial=2*k+1)
    (locked:∀ i,i≠trivial → (v i)^2=h^2)
    (first:(∑ i,v i)=q*(2*e+1)) (second:(∑ i,(v i)^2)=q*(4*k+4*e+1)) :
    h∣q*(2*e+1)-(2*k+1) ∧ q*(4*k+4*e+1-h^2)=(2*k+1)^2-h^2 := by
  constructor
  · have sum:=sum_erase_add univ v (mem_univ trivial)
    rw [first,identity] at sum
    rw [sub_eq_of_eq_add sum.symm]
    apply dvd_sum
    intro i hi
    obtain eq|eq:=sq_eq_sq_iff_eq_or_eq_neg.mp (locked i (ne_of_mem_erase hi))
    · rw [eq]
    · rw [eq];exact dvd_neg.mpr (dvd_refl h)
  have pt (i:I):(v i)^2=(if i=trivial then (2*k+1)^2-h^2 else 0)+h^2:=by
    by_cases eq:i=trivial
    · subst i;simp [identity]
    · simp [eq,locked i eq]
  simp only [pt,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,card] at second
  linarith only [second]

#print axioms locked_traces
end Green33TernaryDeficit
