import Green41NineStripeEscape

/-! # The exact half-width for the nine rotations of Malikiosis, Matolcsi and Ruzsa -/

noncomputable section

namespace Green41NineRotationThreshold

open Complex Green41 Green41RotatedStripeProjection Green41NinePyjamaDirections Green41PyjamaPhaseRows
open scoped Pointwise

def angles : Finset ℝ :=
  Finset.univ.image (fun p : Fin 3 × Fin 3 => arg (normal p.1 p.2))

def Covered (ε : ℝ) : Prop :=
  (⋃ θ ∈ angles, exp ((θ:ℂ)*I) • pyjamaSet ε) = Set.univ

theorem cardinal : angles.card ≤ 9 := by
  exact Finset.card_image_le.trans (by decide)

theorem covered_iff (ε : ℝ) : Covered ε ↔ 2/7 ≤ ε := by
  classical
  constructor
  · intro cover
    by_contra! h
    obtain ⟨x,hx⟩ := Green41NineStripeEscape.escape h
    obtain ⟨θ,hθ,hs⟩ := Set.mem_iUnion₂.mp (Set.eq_univ_iff_forall.mp cover (x:ℂ))
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hθ
    exact hx i j ((rotated (normal_unit i j) x ε).mp hs)
  · intro h
    apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨i,j,k,hk⟩ := hit x
    apply Set.mem_iUnion₂.mpr
    refine ⟨arg (normal i j),Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩,?_⟩
    exact (rotated (normal_unit i j) x ε).mpr ⟨k,hk.trans h⟩

theorem minCopies_le_nine {ε : ℝ} (h : 2/7 ≤ ε) : minCopies ε ≤ 9 := by
  have hm : angles.card ∈ coveringCopies ε := ⟨angles,rfl,(covered_iff ε).mpr h⟩
  exact (Nat.sInf_le hm).trans cardinal

end Green41NineRotationThreshold

#print axioms Green41NineRotationThreshold.covered_iff
#print axioms Green41NineRotationThreshold.minCopies_le_nine
