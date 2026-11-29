import Green33PrimePowerMaskUnits
import Green33SparseMixedFactors
import Green33ReflectedDifferenceTargets

/-! Reflection of a near factor when the opposite mask cancels in
the finite group algebra. This includes prime-power exponents. -/
namespace Green33SparseReflection
open Finset Green33TranslateOverlap Green33BipartiteEnergy Green33TotientObstruction
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G]
variable {p:ℕ} [Fact p.Prime]

theorem mirror_of_mask_unit (A C:Finset G) (t:G) (unit:IsUnit (mask p A))
    (translate:∀ z,mixed A (-C) (z-t)=mixed A C z) : reflected C t := by
  let shift:AddMonoidAlgebra (ZMod p) G:=AddMonoidAlgebra.single t 1
  have eq:mask p A*(shift*mask p (-C))=mask p A*mask p C:=by
    rw [mul_left_comm]
    apply AddMonoidAlgebra.ext
    ext z
    simp only [shift,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,mask_product,neg_add_eq_sub,translate]
  have cancel:=unit.mul_left_cancel eq
  intro y hy
  by_contra absent
  have cmp:=congrArg (fun f:AddMonoidAlgebra (ZMod p) G=>f.coeff (t-y)) cancel
  have mem:-y∈-C:=mem_neg.mpr ⟨y,hy,rfl⟩
  simp only [shift,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,
    show -t+(t-y)=-y by abel,mask_coeff,if_pos mem,if_neg absent] at cmp
  exact one_ne_zero cmp

variable [Fintype G]

theorem sparse_factor_mirror (A C:Finset G) (full:A+C=univ) (e n:ℕ)
    (size:A.card*C.card=Fintype.card G+e)
    (few:(e^3).choose 2*maxDifference C<C.card)
    (torsion:∀ a∈A,p^n • a=0) (primeTo:¬p∣A.card) : ∃ t,reflected C t := by
  obtain ⟨t,h⟩:=small_surplus_translate A C full e size few
  exact ⟨t,mirror_of_mask_unit A C t (mask_unit A n torsion primeTo) h⟩

#print axioms mirror_of_mask_unit
#print axioms sparse_factor_mirror
end Green33SparseReflection
