import Erdos722RegularPackingObstruction
import Erdos722WilsonPairSpectrum

/-! Wilson's rank-two divisibility spectrum with all finite regular groups at once. -/
namespace Erdos722.RegularPacking
open Filter
open scoped Classical
noncomputable section

theorem eventual_regular_pair_spectrum (k : ℕ) (five : 5≤k) :
    ∀ᶠ n : ℕ in atTop,
      (∃ D : Finset (Finset (Fin n)),D.IsBlockDesign 2 k ∧
        ∀ (G : Type) [Group G] [Fintype G],Fintype.card G=n → HasDisjointRightTranslates D G) ↔
        ∀ i<2,(k-i).choose (2-i) ∣ (n-i).choose (2-i) := by
  filter_upwards [PairDesign.pair_design_spectrum k (by omega),eventually_gt_atTop k] with n spec large
  constructor
  · rintro ⟨D,des,_⟩
    exact spec.mp ⟨D,des⟩
  · intro tests
    obtain ⟨D,des⟩ := spec.mpr tests
    refine ⟨D,des,?_⟩
    intro G group finite order
    exact pack_prescribed_group des five (by simpa using large) (by simpa using order.symm)

#print axioms eventual_regular_pair_spectrum
end
end Erdos722.RegularPacking
