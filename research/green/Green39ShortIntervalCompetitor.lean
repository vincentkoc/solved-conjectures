import Green39ProgressionMinima

/-! # A short thickening where two intervals beat every single progression -/

open Finset Green39ProgressionErosion Green39ProgressionMinima
open scoped Pointwise

namespace Green39ShortIntervalCompetitor

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def sample : Finset (ZMod 23) := {2,6,11,14}
def centres : Finset (ZMod 23) := {0,1,2,3,7,8,9,10}
private def segment (d : ZMod 23) (n : ℕ) := (range n).image fun j : ℕ => (j:ZMod 23)*d

private theorem spell (d : ZMod 23) (n : ℕ) : interval d n=segment d n := by
  unfold interval segment
  apply image_congr
  intro i _
  exact nsmul_eq_mul ..

set_option maxRecDepth 100000 in
private theorem no_nine : ∀ d : ZMod 23,d≠0 → sample+segment d 9≠univ := by unfold sample segment;decide +kernel

private theorem ten : sample+segment 2 10=univ := by unfold sample segment;decide +kernel
private theorem union_covers : sample+centres=univ := by decide +kernel
private theorem expansion : (centres+segment 1 2).card=10 := by unfold centres segment;decide +kernel

theorem witness : sample.card=Nat.sqrt 23 ∧ leastAP sample=10 ∧ leastExpansion sample 2 ≤ 10 := by
  have nonempty : sample.Nonempty := ⟨2,by decide⟩
  have upper : leastAP sample ≤ 10 := ap_le ⟨2,by decide,by simpa only [spell] using ten⟩
  have lower : 9 < leastAP sample := by
    by_contra! small
    obtain ⟨d,nz,ok⟩ := ap_optimal sample nonempty
    apply no_nine d nz
    apply eq_univ_of_forall
    intro x
    have sub : interval d (leastAP sample)⊆interval d 9 := image_subset_image (range_mono small)
    rw [←spell]
    exact (add_subset_add (Subset.rfl : sample⊆sample) sub) (ok ▸ mem_univ x)
  refine ⟨by unfold sample;decide +kernel,by omega,?_⟩
  apply expansion_le
  exact ⟨1,one_ne_zero,centres,union_covers,by simpa only [spell] using expansion⟩

#print axioms witness

end Green39ShortIntervalCompetitor
