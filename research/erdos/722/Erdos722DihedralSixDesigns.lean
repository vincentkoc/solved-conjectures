import Erdos722RegularGroupSpectrum
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Nonabelian regular packings at all sufficiently large orders six modulo thirty. -/
namespace Erdos722.RegularPacking
open Filter
open scoped Classical
noncomputable section

private theorem dihedral_admissible (q : ℕ) :
    ∀ i<2,(6-i).choose (2-i) ∣ (30*q+6-i).choose (2-i) := by
  intro i hi
  interval_cases i
  · change 15 ∣ (30*q+6).choose 2
    refine ⟨(5*q+1)*(6*q+1),?_⟩
    rw [Nat.choose_two_right]
    have eq : (30*q+6)*(30*q+6-1)=15*((5*q+1)*(6*q+1))*2 := by
      rw [show 30*q+6-1=30*q+5 by omega]
      ring
    rw [eq,Nat.mul_div_cancel _ (by decide)]
  · simp only [Nat.reduceSub,Nat.choose_one_right]
    exact ⟨6*q+1,by omega⟩

theorem eventual_dihedral_six :
    ∀ᶠ q : ℕ in atTop,
      (¬IsMulCommutative (DihedralGroup (15*q+3))) ∧
      ∃ D : Finset (Finset (Fin (30*q+6))),D.IsBlockDesign 2 6 ∧
        HasDisjointRightTranslates D (DihedralGroup (15*q+3)) := by
  obtain ⟨N,high⟩ := eventually_atTop.mp (eventual_regular_pair_spectrum 6 (by decide))
  filter_upwards [eventually_ge_atTop N] with q large
  obtain ⟨D,des,all⟩ := (high (30*q+6) (by omega)).mpr (dihedral_admissible q)
  let : NeZero (15*q+3) := ⟨by omega⟩
  refine ⟨DihedralGroup.not_commutative (by omega) (by omega),D,des,all _ ?_⟩
  rw [DihedralGroup.card]
  omega

#print axioms eventual_dihedral_six
end
end Erdos722.RegularPacking
