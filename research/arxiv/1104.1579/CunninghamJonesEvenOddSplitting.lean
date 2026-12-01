import CunninghamJonesOddDegreeReference
import CunninghamJonesDyadicRootStability

/-! All even constants give the same local splitting field in a fixed odd degree. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module
open scoped Classical
noncomputable section

theorem even_constant_small {m : ℕ} (even : Even m) : ‖(m:Dyadic)‖<1 := by
  obtain ⟨a,ha⟩ := even
  have intbound : ‖(a:Dyadic)‖≤1 := by
    simpa using (int_norm (a:ℤ)).trans_le (Padic.norm_int_le_one (p:=2) a)
  have two : ‖(2:Dyadic)‖=(2:ℝ)⁻¹ := by simpa using (int_norm 2).trans (Padic.norm_p (p:=2))
  have eq : m=2*a := by omega
  rw [eq,Nat.cast_mul,Nat.cast_ofNat,norm_mul,two]
  linarith

theorem even_shift_small {m j : ℕ} (even : Even m) {x : Dyadic}
    (hx : x∈(finiteLocal 0 j).rootSet Dyadic) :
    ‖((finiteLocal m j).map (algebraMap ℚ_[2] Dyadic)).eval x‖<1 := by
  have shift : finiteLocal m j=C (m:ℚ_[2])+finiteLocal 0 j := by
    rw [geometric_model m j,geometric_model 0 j];simp
  have root := Polynomial.aeval_eq_zero_of_mem_rootSet hx
  rw [shift,Polynomial.map_add,eval_add,Polynomial.map_C,eval_C,map_natCast,Polynomial.eval_map,
    ←aeval_def,root,add_zero]
  exact even_constant_small even

theorem even_zero_splitting {m j : ℕ} (even : Even m) (odd : Odd j) :
    localSplitting (finiteLocal m j)=localSplitting (finiteLocal 0 j) := by
  apply Eq.symm
  apply stable_splitting_field ((finite_monic odd.pos).map _) (zero_reference_separable odd.pos)
    ((finiteLocal_degree m odd.pos).trans (finiteLocal_degree 0 odd.pos).symm)
    (fun _ hx _ hy ne => zero_reference_apart odd hx hy ne)
  exact fun _ hx => even_shift_small even hx

theorem zero_reference_field {j : ℕ} (odd : Odd j) {z : Dyadic} (prim : IsPrimitiveRoot z j) :
    localSplitting (finiteLocal 0 j)=ℚ_[2]⟮z⟯ := by
  let : NeZero j := ⟨odd.pos.ne'⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases (zero_reference_roots odd.pos x).mp hx with rfl|⟨pow,_⟩
    · exact zero_mem _
    · obtain ⟨i,_,hi⟩ := prim.eq_pow_of_pow_eq_one pow
      rw [←hi];exact pow_mem (mem_adjoin_simple_self _ _) _
  · apply adjoin_simple_le_iff.mpr
    by_cases one : z=1
    · rw [one];exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ((zero_reference_roots odd.pos z).mpr (.inr ⟨prim.pow_eq_one,one⟩))

theorem even_odd_field {m j : ℕ} (even : Even m) (odd : Odd j) {z : Dyadic} (prim : IsPrimitiveRoot z j) :
    localSplitting (finiteLocal m j)=ℚ_[2]⟮z⟯ :=
  (even_zero_splitting even odd).trans (zero_reference_field odd prim)

#print axioms even_zero_splitting
#print axioms even_odd_field
end
end CunninghamChain.JonesFactorCounting.TameFields
