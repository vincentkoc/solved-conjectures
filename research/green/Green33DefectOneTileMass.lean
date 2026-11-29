import Green33DefectOneIntegralFrobenius

/-! Coefficient mass, positivity and the uniform mask for ordinary
integer convolution on a finite abelian group. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def total (A:Mask G):ℤ:=∑ z:G,A.coeff z

theorem whole_times (A:Mask G):whole G*A=(total A:Mask G)*whole G:=by
  ext z;rw [flat_product,scalar_coeff,whole,vector_coeff,mul_one];rfl

theorem total_mul (A B:Mask G):total (A*B)=total A*total B:=by
  have h:=mul_assoc (whole G) A B
  rw [whole_times A,mul_assoc,whole_times B,←mul_assoc,←Int.cast_mul,whole_times (A*B)] at h
  have g:=congrArg (fun X:Mask G=>X.coeff 0) h
  simpa only [scalar_coeff,whole,vector_coeff,mul_one] using g.symm

theorem coeff_conv (A B:Mask G) (z:G):(A*B).coeff z=∑ t:G,A.coeff t*B.coeff (-t+z):=by
  conv_lhs=>rw [←expand A,vector,sum_mul]
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single_mul_apply]

theorem positive_product (A B:Mask G) (ha:∀ z,0≤A.coeff z) (hb:∀ z,0≤B.coeff z):
    ∀ z,0≤(A*B).coeff z:=by
  intro z;rw [coeff_conv];exact sum_nonneg (fun t _=>mul_nonneg (ha t) (hb _))

theorem power_uniform (A:Mask G) (n:ℕ):A^n*whole G=(total A:Mask G)^n*whole G:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    calc A^(n+1)*whole G = A*(A^n*whole G):=by rw [pow_succ',mul_assoc]
         _=(total A:Mask G)^n*(whole G*A):=by rw [ih];ring
         _=_:=by rw [whole_times,pow_succ];ring

#print axioms total_mul
#print axioms power_uniform
end
end Green33FiniteDefectOne
