import Green33SquareOrderIntegralMasks
import Green33EvenOrderDoublingCosets

/-! Projected integral masks count every preimage and carry the full
group sum to its constant fibre size on a surjective quotient. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect
open scoped Classical
variable {G K V:Type} [AddCommGroup G] [AddCommGroup K] [AddCommGroup V]

def push (φ:G→+K):Mask G→+*Mask K:=AddMonoidAlgebra.mapDomainRingHom ℤ φ

theorem push_point (φ:G→+K) (x:G) (a:ℤ):push φ (AddMonoidAlgebra.single x a)=AddMonoidAlgebra.single (φ x) a:=
  AddMonoidAlgebra.mapDomain_single ..

variable [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem push_coeff (φ:G→+K) (A:Mask G) (z:K):
    (push φ A).coeff z=∑ x∈univ.filter (fun x=>φ x=z),A.coeff x:=by
  conv_lhs=>rw [←expand A,vector,map_sum]
  simp only [push_point,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply,sum_filter]

theorem push_mass (φ:G→+K) (A:Mask G):(∑ z:K,(push φ A).coeff z)=∑ x:G,A.coeff x:=by
  simp only [push_coeff];exact sum_fiberwise_of_maps_to (fun _ _=>mem_univ _ ) _

theorem push_whole (φ:G→+K) (onto:Function.Surjective φ):
    push φ (whole G)=((groupFiber φ 0).card:Mask K)*whole K:=by
  ext z
  rw [push_coeff,show ((groupFiber φ 0).card:Mask K)=(((groupFiber φ 0).card:ℤ):Mask K) by simp,
    scalar_coeff]
  simp only [whole,vector_coeff,mul_one,sum_const,nsmul_eq_mul,mul_one]
  obtain ⟨u,rfl⟩:=onto z
  exact_mod_cast fiber_at_image φ u

omit [Fintype K] [DecidableEq K] in
theorem push_comp (φ:G→+K) (ψ:K→+V) (A:Mask G):push ψ (push φ A)=push (ψ.comp φ) A:=by
  conv_lhs=>rw [←expand A,vector,map_sum,map_sum]
  conv_rhs=>rw [←expand A,vector,map_sum]
  simp only [push_point,AddMonoidHom.comp_apply]

theorem doubled_push (φ:G→+K) (A:Mask G):
    push φ (push (doubling G) A)=push (doubling K) (push φ A):=by
  rw [push_comp,push_comp]
  rw [show φ.comp (doubling G)=(doubling K).comp φ by ext x;simp [doubling]]

theorem push_law (φ:G→+K) (onto:Function.Surjective φ) (A:Mask G) (k L:ℤ)
    (eq:A^2+push (doubling G) A=(k:Mask G)+(L:Mask G)*whole G):
    (push φ A)^2+push (doubling K) (push φ A)=
      (k:Mask K)+((L*((groupFiber φ 0).card:ℤ):ℤ):Mask K)*whole K:=by
  have cert:=congrArg (push φ) eq
  simpa only [map_add,map_mul,map_intCast,map_pow,doubled_push,push_whole φ onto,Int.cast_mul,
    Int.cast_natCast,mul_assoc] using cert

#print axioms push_coeff
#print axioms push_law
end
end Green33SquareOrder
