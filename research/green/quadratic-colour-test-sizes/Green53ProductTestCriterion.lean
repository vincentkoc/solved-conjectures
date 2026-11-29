import Green53CompleteColourTests
import Green53ProductDirectionKernel
import Green53SurjectiveColourMarginals

/-! # Exactness of marginal tests for the entire common kernel -/

open scoped Pointwise

open scoped Classical Pointwise
namespace Green53ColourProducts

local notation "F" => ZMod 2
variable {ι U V W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem product_test_iff (f : U → V) (onto : Function.Surjective f) (Y : Set (ι → V)) :
    selected_doubles (product_map f) Y={0} ↔
      ∀ i : ι, selected_doubles f ((fun y => y i) '' Y)={0} := by
  classical
  rw [marginal_intersection]
  constructor
  · intro eq' i
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (zero_difference _ onto _))
    intro a ha
    let z (j : ι) := if j=i then a else 0
    have mem : z∈{h : ι → U | ∀ j,h j∈selected_doubles f ((fun y => y j) '' Y)} := by
      intro j
      by_cases e : j=i
      · subst j;simpa [z] using ha
      · simpa [z,e] using zero_difference f onto ((fun y => y j) '' Y)
    rw [eq',Set.mem_singleton_iff] at mem
    simpa [z] using congrFun mem i
  · intro cond
    ext x
    simp only [Set.mem_setOf_eq,cond,Set.mem_singleton_iff]
    exact ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem projected_test_iff (f : U → V) (L : W →ₗ[F] U) (onto : Function.Surjective L) (Y : Set V) :
    selected_doubles (f ∘ L) Y=(L.ker : Set W) ↔ selected_doubles f Y={0} := by
  rw [padded_kernel f L onto Y]
  change L ⁻¹' selected_doubles f Y=L ⁻¹' {0} ↔ _
  exact (Set.preimage_injective.mpr onto).eq_iff

end Green53ColourProducts

#print axioms Green53ColourProducts.product_test_iff
#print axioms Green53ColourProducts.projected_test_iff
