import Green53AntipodalRadiusBarrier
import Green53ShortCapVolumes
import Green53ExceptionalShiftPins

/-! # The necessary cap inequality for two uncovered endpoints -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem distance_to_antipode {n:ℕ} (x y:Cube n) :
    hammingDist (x+y) (x+1)=(zeros y).card := by
  classical
  unfold hammingDist zeros
  congr 1
  apply filter_congr
  intro j _
  exact (show ∀ a b:ZMod 2,a+b≠a+1 ↔ b=0 from by decide) _ _

theorem pair_budget {n:ℕ} (x y c:Cube n) :
    hammingDist x c+hammingDist (x+y) c≤n+(zeros y).card := by
  have tri := hammingDist_triangle (x+y) (x+1) c
  rw [distance_to_antipode] at tri
  have anti := antipodal_distances x c
  omega

theorem necessary_capacity {K n R:ℕ} (b:Fin K→Frame n) (c:Fin K→Cube n) (y:Cube n)
    (live:(witnesses b c y R).Nonempty) : ∀ i,2*(R+1)≤n+(zeros (b i y)).card := by
  obtain ⟨x,h⟩ := live
  intro i
  obtain ⟨lo,hi⟩ := (mem_filter.mp h).2 i
  rw [map_add] at hi
  have budget := pair_budget (b i x) (b i y) (c i)
  omega

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.distance_to_antipode
#print axioms Green53ExactMedianCaps.pair_budget
#print axioms Green53ExactMedianCaps.necessary_capacity
