import Erdos510CosineGridFrequencies

/-! For distinct positive labels, exactly one signed letter cancels a
given letter. The second signed moment is twice the sum of squared weights. -/

open Finset Erdos510CosineGridFrequencies

namespace Erdos510CosineVariance

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem cancels (a : ι → ℕ) (pos : ∀ i,0<a i) (inj : Function.Injective a)
    (u v : ι × Bool) : signed a u + signed a v=0 ↔ v=(u.1,!u.2) := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  have hi := pos i
  have hj := pos j
  constructor
  · intro h
    have ij : j=i := inj (by cases x <;> cases y <;> simp [signed] at h <;> omega)
    subst j
    cases x <;> cases y <;> simp [signed] at h ⊢ <;> omega
  · intro h
    have ij := congrArg Prod.fst h
    have sign := congrArg Prod.snd h
    change j=i at ij
    change y=(!x) at sign
    subst j
    subst y
    cases x <;> simp [signed]

theorem second (a : ι → ℕ) (w : ι → ℝ) (pos : ∀ i,0<a i) (inj : Function.Injective a) :
    words a w 2=2*∑ i,(w i)^2 := by
  classical
  let C (z : (ι × Bool) × (ι × Bool)) :=
    if signed a z.1+signed a z.2=0 then w z.1.1*w z.2.1 else 0
  have reindex : words a w 2=∑ z,C z := by
    unfold words
    simp only [Fin.sum_univ_two,Fin.prod_univ_two]
    exact (finTwoArrowEquiv (ι × Bool)).sum_comp C
  rw [reindex,Fintype.sum_prod_type]
  have row (u : ι × Bool) : (∑ v,C (u,v))=(w u.1)^2 := by
    simp [C,cancels a pos inj,sq]
  simp only [row,Fintype.sum_prod_type,Fintype.sum_bool,← two_mul,← mul_sum]

end Erdos510CosineVariance
