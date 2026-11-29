import Green33SquareOrderMaskAutomorphisms

/-! An integral solution on a nontrivial odd quotient has a single
exceptional coefficient when one reduction is nilpotent. -/
namespace Green33SquareOrder
noncomputable section
open Finset
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem integer_faithful (a:ℤ) (v:G) (hv:v≠0) (h:(a:Reduced G)=0):a=0:=by
  have van:Ideal.Quotient.mk (flatIdeal G) (a:Mask G)=0:=by simpa only [map_intCast] using h
  have gap:=equal_gap _ van 0 v
  simpa [AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Ne.symm hv] using gap

theorem mask_spike (e:G≃+G) (A:Mask G) (k L:ℤ) (p:ℕ) (prime:2≤p)
    (eq:A^2+move e A=(k:Mask G)+(L:Mask G)*whole G) (pk:(p:ℤ)∣k)
    (nil:∃ m:ℕ,(p:Mask G)∣A^m) (v:G) (hv:v≠0):
    ∃ a C:ℤ,A=(a:Mask G)+(C:Mask G)*whole G ∧ a^2+a=k ∧ (p:ℤ)∣a :=by
  let π:=Ideal.Quotient.mk (flatIdeal G)
  let β:=reducedMove e
  have eQ:(π A)^2+β (π A)=k:=by
    change (π A)^2+π (move e A)=k
    rw [←map_pow,←map_add,eq,map_add,map_mul,map_intCast,map_intCast,whole_zero,mul_zero,add_zero]
  obtain ⟨m,w,hw⟩:=nil
  have div:(p:Reduced G)∣(π A)^m:=⟨π w,by rw [←map_pow,hw,map_mul,map_natCast]⟩
  let C:=A.coeff v
  let a:=A.coeff 0-C
  have form:A=(a:Mask G)+(C:Mask G)*whole G:=by
    ext z
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalar_coeff,whole,vector_coeff,mul_one]
    simp only [AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases zero:z=0
    · subst z;simp [a]
    rw [if_neg (Ne.symm zero),zero_add]
    exact off_axis e A k p prime eQ pk ⟨m,div⟩ z v zero hv
  have sx:π A=(a:Reduced G):=by rw [form,map_add,map_mul,map_intCast,map_intCast,whole_zero,mul_zero,add_zero]
  have root:a^2+a=k:=by
    apply sub_eq_zero.mp;apply integer_faithful _ v hv
    rw [sx,map_intCast] at eQ
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_pow,sub_eq_zero] using eQ
  have seed:=nilpotent_seed β p k (π A) eQ pk m div
  have d:((p:ℤ):Reduced G)∣π A:=by simpa only [Int.cast_natCast] using seed
  exact ⟨a,C,form,root,divisible_gap A (p:ℤ) d 0 v⟩

#print axioms mask_spike
end
end Green33SquareOrder
