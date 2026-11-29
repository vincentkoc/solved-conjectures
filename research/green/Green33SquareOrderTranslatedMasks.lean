import Green33SquareOrderMaskQuotients
import Green33ReflectionRigidity

/-! Ordinary, repeated-label sums give the square and doubling
coefficients of an integral mask. Translation moves the exceptional point. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect Green33ReflectionRigidity Green33Multiplicity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def pt (g:G):Mask G:=AddMonoidAlgebra.single g 1
def labels (D:Finset G):Mask G:=∑ a∈D,pt a

theorem labels_sq (D:Finset G) (z:G):((labels D)^2).coeff z=(reps D z:ℤ):=by
  simp only [labels,pow_two,sum_mul,mul_sum,pt,AddMonoidAlgebra.single_mul_single,one_mul,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,
    reps,card_filter,sum_product,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact sum_comm

omit [Fintype G] in
theorem labels_double (D:Finset G) (z:G):(push (doubling G) (labels D)).coeff z=(diagonalReps D z:ℤ):=by
  simp only [labels,map_sum,pt,push_point,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,diagonalReps,card_filter,doubling,
    AddMonoidHom.add_apply,AddMonoidHom.id_apply,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

omit [Fintype G] [DecidableEq G] in
theorem pt_mul (x y:G):pt x*pt y=pt (x+y):=by simp [pt,AddMonoidAlgebra.single_mul_single]

omit [Fintype G] [DecidableEq G] in
theorem shift_coeff (A:Mask G) (x z:G):(A*pt x).coeff z=A.coeff (z-x):=by
  rw [pt,AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (z-x) (fun _ _=>eq_sub_iff_add_eq.symm),mul_one]

theorem shift_whole (x:G):whole G*pt x=whole G:=by ext z;simp only [shift_coeff,whole,vector_coeff]

theorem centered_law (A:Mask G) (k L:ℤ) (v a:G) (half:a+a=v)
    (eq:A^2+push (doubling G) A=(k:Mask G)*pt v+(L:Mask G)*whole G):
    (A*pt (-a))^2+push (doubling G) (A*pt (-a))=(k:Mask G)+(L:Mask G)*whole G:=by
  have dm:push (doubling G) (pt (-a))=pt (-(a+a)):=by
    rw [pt,push_point];simp [pt,doubling]
  have sq:(pt (-a))^2=pt (-(a+a)):=by rw [pow_two,pt_mul];simp
  rw [mul_pow,sq,map_mul,dm,←add_mul,eq,add_mul,mul_assoc,mul_assoc,shift_whole,pt_mul,half,add_neg_cancel]
  simp [pt,←AddMonoidAlgebra.one_def]

theorem label_total (D:Finset G):(∑ z:G,(labels D).coeff z)=D.card:=by
  simp only [labels,pt,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [sum_comm];simp

theorem shift_total (A:Mask G) (a:G):(∑ z:G,(A*pt a).coeff z)=∑ z:G,A.coeff z:=by
  simp only [shift_coeff]
  exact Fintype.sum_equiv (Equiv.addRight (-a)) _ _ (fun z=>congrArg (fun u=>A.coeff u) (sub_eq_add_neg z a))

#print axioms labels_sq
#print axioms centered_law
end
end Green33SquareOrder
