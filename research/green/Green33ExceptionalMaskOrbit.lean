import Green33ExceptionalScalarOrbit
import Green33MooreSingularFifth
import Green33MooreExactProfile
import Green33DefectOneMixedProjection

/-! Frobenius and doubling on the group algebra of a group of order 243. -/
namespace Green33ExceptionalOrder
noncomputable section
open Finset Green33EvenOrderDefect Green33CrossDilation Green33SparseReflection
open Green33ReflectionRigidity
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

abbrev A (G:Type) [AddCommGroup G] := AddMonoidAlgebra K G

def move (G:Type) [AddCommGroup G] : A G →+* A G :=
  AddMonoidAlgebra.mapDomainRingHom K (doubling G)

omit [DecidableEq G] [Fintype G] in
theorem iter_mask (D:Finset G) (n:ℕ) :
    (move G)^[n] (mask 487 D)=∑ a∈D,AddMonoidAlgebra.single ((2^n) • a) (1:K) := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,map_sum]
    apply sum_congr rfl
    intro a _
    rw [show move G (AddMonoidAlgebra.single (2^n • a) (1:K)) =
        AddMonoidAlgebra.single (doubling G (2^n • a)) (1:K) from AddMonoidAlgebra.mapDomain_single ..]
    congr 1
    rw [pow_succ',mul_smul,two_nsmul]
    rfl

theorem mask_orbit (D:Finset G) (order:Fintype.card G=243) (st:reflectedPart D 0=D) :
    (move G)^[81] (mask 487 D)=mask 487 D := by
  have kill (a:G) : 243 • a=0 := by rw [←order];exact card_nsmul_eq_zero
  have neg (a:G) : 2^81 • a= -a := by
    apply eq_neg_of_add_eq_zero_left
    rw [show (2^81:ℕ) • a+a=(2^81+1:ℕ) • a by rw [add_nsmul,one_nsmul]]
    rw [show (2^81+1:ℕ)=((2^81+1)/243)*243 by decide +kernel,mul_smul,kill,smul_zero]
  rw [iter_mask];simp only [neg]
  rw [mask]
  apply sum_equiv (Equiv.neg G)
  · intro a;simpa only [Equiv.neg_apply,st,zero_sub] using (reflect_mem_iff D 0 a).symm
  · intro _ _;rfl

omit [DecidableEq G] in
theorem frobenius_mask (D:Finset G) (order:Fintype.card G=243) :
    (mask 487 D)^487=mask 487 D := by
  let _ : CharP (A G) 487 := charP_of_injective_algebraMap (algebraMap K (A G)).injective 487
  rw [mask,sum_pow_char 487]
  apply sum_congr rfl
  intro x _
  have k : 243 • x=0 := by rw [←order];exact card_nsmul_eq_zero
  have e : 487 • x=x := by
    rw [show (487:ℕ)=2*243+1 by decide,add_nsmul,mul_smul,k,smul_zero,one_nsmul,zero_add]
  rw [AddMonoidAlgebra.single_pow,e,one_pow]

#print axioms mask_orbit
#print axioms frobenius_mask
end
end Green33ExceptionalOrder
