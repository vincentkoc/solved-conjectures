import Erdos722BudgetedPencilPaths
import Erdos722ProductSumFiltration

/-! Changing either scalar factor of a frame direction uses only pivots.
All directions in its product coset are therefore available at cost zero. -/
namespace Erdos722.PencilDistances
open CompositumPencils OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K)
variable [Fintype E] [Fintype F]

theorem scale_free {y v a : K} (hv : v≠0) (na : a≠0) (ha : a∈E ∨ a∈F) :
    Within (design E∪design F) ∞ (finiteFrame y v) 0 (finiteFrame y (v*a)) := by
  refine Within.pivot (g:=finiteFrame y v) (h:=finiteFrame y (v*a)) .refl ?_ rfl
  apply (coordinate_step E F hv (mul_ne_zero hv na)).mpr
  rcases ha with ha|ha
  · exact ⟨E,Or.inl rfl,0,E.zero_mem,a,ha,by simp,rfl⟩
  · exact ⟨F,Or.inr rfl,0,F.zero_mem,a,ha,by simp,rfl⟩

theorem pivot_product {y v w : K} (hv : v≠0) (h : directionProduct E F w) :
    Within (design E∪design F) ∞ (finiteFrame y v) 0 (finiteFrame y (v*w)) := by
  obtain ⟨a,ha,na,b,hb,nb,rfl⟩ := h
  simpa only [mul_assoc] using (scale_free E F (y:=y) hv na (Or.inl ha)).append
    (scale_free E F (mul_ne_zero hv na) nb (Or.inr hb))

omit [DecidableEq K] [Fintype K] [Fintype E] [Fintype F] in
theorem product_inverse {w : K} (h : directionProduct E F w) : directionProduct E F w⁻¹ := by
  obtain ⟨a,ha,na,b,hb,nb,rfl⟩ := h
  exact ⟨a⁻¹,E.inv_mem ha,inv_ne_zero na,b⁻¹,F.inv_mem hb,inv_ne_zero nb,by simp [mul_comm]⟩

theorem shift_current {y v : K} (hv : v≠0) :
    Within (design E∪design F) ∞ (finiteFrame y v) 1 (finiteFrame (y+v) v) := by
  apply Within.move .refl
  exact (coordinate_step E F hv hv).mpr ⟨E,Or.inl rfl,1,E.one_mem,1,E.one_mem,by simp,by simp⟩

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.scale_free
#print axioms Erdos722.PencilDistances.pivot_product
#print axioms Erdos722.PencilDistances.product_inverse
#print axioms Erdos722.PencilDistances.shift_current
