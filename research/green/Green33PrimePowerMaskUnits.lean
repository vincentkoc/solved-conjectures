import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Green33SignedMixedSurpluses

/-! In characteristic p, a set of cardinality prime to p has an
invertible mask in the group algebra of a finite abelian p-group. -/
namespace Green33SparseReflection
open Finset Green33BipartiteEnergy
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G]
variable {p:ℕ} [Fact p.Prime]

noncomputable def mask (p:ℕ) (A:Finset G):AddMonoidAlgebra (ZMod p) G:=
  ∑ a∈A,AddMonoidAlgebra.single a 1

omit [DecidableEq G] in
theorem mask_unit (A:Finset G) (n:ℕ) (torsion:∀ a∈A,p^n • a=0) (size:¬p∣A.card):
    IsUnit (mask p A) := by
  let _ : CharP (AddMonoidAlgebra (ZMod p) G) p:=charP_of_injective_algebraMap (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) G)).injective p
  have pow:(mask p A)^(p^n)=(A.card:AddMonoidAlgebra (ZMod p) G):=by
    rw [mask,sum_pow_char_pow p n]
    calc
      _=∑ _a∈A,(1:AddMonoidAlgebra (ZMod p) G):=by
        apply sum_congr rfl;intro a ha
        rw [AddMonoidAlgebra.single_pow,torsion a ha,one_pow,←AddMonoidAlgebra.one_def]
      _=_:=by simp
  apply (isUnit_pow_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
  rw [pow]
  have nz:(A.card:ZMod p)≠0:=fun h=>size ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simpa using (isUnit_iff_ne_zero.mpr nz).map (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) G))

omit [AddCommGroup G] in
theorem mask_coeff (A:Finset G) (z:G):(mask p A).coeff z=if z∈A then 1 else 0:=by
  simp only [mask,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  simp

theorem mask_product (A C:Finset G) (z:G):
    (mask p A*mask p C).coeff z=(mixed A C z:ZMod p) := by
  simp only [mask,sum_mul,mul_sum,AddMonoidAlgebra.single_mul_single,one_mul,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,
    mixed,card_filter,sum_product,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]

#print axioms mask_unit
#print axioms mask_coeff
#print axioms mask_product
end Green33SparseReflection
