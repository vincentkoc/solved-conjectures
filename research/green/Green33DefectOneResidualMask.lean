import Green33DefectOneHallMarginals

/-! A uniform tile contributes a constant to its self-sum and doubled
mask. The opposite tile therefore satisfies an exact scalar square law,
whose constant coefficient is determined by its total mass. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {K:Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem uniform_mask (A:Mask K) (h:∀ u v,A.coeff u=A.coeff v):A=(A.coeff 0:Mask K)*whole K:=by
  ext z;rw [scalar_coeff,whole,vector_coeff,mul_one];exact h z 0

theorem residual_law (A B:Mask K) (C c:ℕ) (odd:Odd (Fintype.card K))
    (uniform:∀ x y,A.coeff x=A.coeff y)
    (law:A^2+push (doubling _) A+(B^2+push (doubling _) B)=(C:Mask K)+(c:Mask K)*whole _):
    ∃ L:ℤ,B^2+push (doubling _) B=(C:Mask K)+(L:Mask K)*whole _:=by
  let a:=A.coeff 0
  let d:=(push (doubling K) A).coeff 0
  have sq:A^2=((a*total A:ℤ):Mask K)*whole K:=by
    calc A^2=A*A:=pow_two _
         _=(a:Mask K)*(whole K*A):=by nth_rw 1 [uniform_mask A uniform];rw [mul_assoc]
         _=_:=by rw [whole_times,Int.cast_mul,mul_assoc]
  have du:=uniform_mask _ (doubled_uniform _ odd uniform)
  change push (doubling K) A=(d:Mask K)*whole K at du
  refine ⟨(c:ℤ)-a*total A-d,?_⟩
  rw [sq,du,Int.cast_mul] at law
  push_cast
  linear_combination law

theorem residual_mass (B:Mask K) (n:ℕ) (mass:total B=n) (L:ℤ)
    (eq:B^2+push (doubling _) B=((2*n:ℕ):Mask K)+(L:Mask K)*whole _):
    L*(Fintype.card K:ℤ)=(n:ℤ)*(n-1):=by
  have h:=congrArg total eq
  have ad (X Y:Mask K):total (X+Y)=total X+total Y:=by simp only [total,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,sum_add_distrib]
  have id:total ((2*n:ℕ):Mask K)=(2*n:ℕ):=by
    simp [total,AddMonoidAlgebra.natCast_def,Finsupp.single_apply]
  have fl:total ((L:Mask K)*whole K)=L*Fintype.card K:=by
    simp [total,scalar_coeff,whole,vector_coeff,mul_comm]
  have pu:total (push (doubling K) B)=total B:=push_mass _ _
  rw [ad,ad,pow_two,total_mul,pu,id,fl,mass] at h
  push_cast at h
  linarith only [h]

#print axioms residual_law
#print axioms residual_mass
end
end Green33FiniteDefectOne
