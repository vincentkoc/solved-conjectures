import Green39ErodedIntervalGrowth

/-! # A canonical covering complement with the same interval expansion -/

open Finset
open scoped Pointwise

namespace Green39CanonicalErodedCover

open Green39ProgressionErosion

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem contained (U : Finset G) (d : G) (k : ℕ) :
    erosion U d k+interval d k⊆U := by
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_add.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨xin,kept⟩ := mem_sdiff.mp hx
  have ir := mem_range.mp hi
  have step (j : ℕ) (small : j<k) : x+j • d∈U := by
    induction j with
    | zero => simpa using xin
    | succ j ih =>
      have before := ih (by omega)
      by_contra after
      have endj : x+j • d∈ends U d := mem_filter.mpr ⟨before,by simpa [succ_nsmul,add_assoc] using after⟩
      apply kept
      apply mem_image.mpr
      refine ⟨(x+j • d,j),mem_product.mpr ⟨endj,mem_range.mpr (by omega)⟩,?_⟩
      simp
  exact step i ir

theorem exact_expansion (T : Finset G) (d : G) {k : ℕ} (kp : 0<k) :
    erosion (T+interval d k) d k+interval d k=T+interval d k :=
  Subset.antisymm (contained _ _ _) (add_subset_add (subset T d kp) (Subset.rfl : interval d k⊆interval d k))

theorem covering [Fintype G] (T A : Finset G) (d : G) {k : ℕ} (kp : 0<k)
    (full : A+T=univ) :
    A+erosion (T+interval d k) d k=univ :=
  eq_univ_of_forall (fun x => (add_subset_add (Subset.rfl : A⊆A) (subset T d kp)) (full ▸ mem_univ x))

#print axioms exact_expansion
#print axioms covering

end Green39CanonicalErodedCover
