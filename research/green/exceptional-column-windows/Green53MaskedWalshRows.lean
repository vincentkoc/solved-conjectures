import Green53WalshFrameRows

/-! # Restricting binary coordinate readings to a set of input coordinates -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical
variable {J : Type*} [Fintype J]

noncomputable def mask (L : Finset J) (x : V J) : V J := fun j => if j∈L then x j else 0

theorem form_mask (L : Finset J) (r x : V J) :
    form (mask L r) x = form r (mask L x) := by
  classical
  change (∑ j,(mask L r) j*x j)=∑ j,r j*(mask L x) j
  apply sum_congr rfl
  intro j _
  by_cases hj:j∈L <;> simp [mask,hj]

theorem mask_of_agree (L : Finset J) {x y : V J} (h : ∀ j∉L, x j=y j) :
    mask L (x-y)=x-y := by
  classical
  funext j
  by_cases hj:j∈L
  · simp [mask,hj]
  · simp [mask,hj,h j hj]
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.mask
#print axioms Green53ExceptionalColumns.form_mask
#print axioms Green53ExceptionalColumns.mask_of_agree
