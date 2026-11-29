import Green33SimultaneousExcess
import Green33ParitySlideCoordinates

/-! Joint cyclic excess grows even when the individual excesses oscillate. -/

namespace Green33Projection

open Finset Filter Green33MixedKernel
open scoped Pointwise Classical Topology

theorem cyclic_power_budget (n : ℕ+) (B C : Finset (ZMod n))
    (BB : B+B=univ) (BC : B+C=univ) (h : ℝ) (hh : 0 ≤ h)
    (basis : (B.card:ℝ)^2 ≤ 2*n.val+h*B.card)
    (cover : (B.card:ℝ)*C.card ≤ n.val+h*B.card) :
    (B.card:ℝ) ≤ (768*(h+1))^6 := by
  have fiber (z : ZMod n) : (univ.filter (fun y : ZMod n => y+y=z)).card ≤ 2 := by
    simpa using Green33ParitySlides.double_bad (v:=n) ({z}:Finset (ZMod n))
  have bound := bounded_cost_size B C BB BC 2 fiber h hh
    (by simpa only [ZMod.card] using basis) (by simpa only [ZMod.card] using cover)
  norm_num at bound
  exact bound

theorem cyclic_joint_excess_tendsto {ι : Type*} (l : Filter ι) (n : ι → ℕ+)
    (B C : (i : ι) → Finset (ZMod (n i))) (BB : ∀ i, B i+B i=univ) (BC : ∀ i, B i+C i=univ)
    (growth : Tendsto (fun i => ((B i).card:ℝ)) l atTop) :
    Tendsto (fun i => max (basisDefect (B i).card (n i).val)
      (coverDefect (B i).card (C i).card (n i).val)) l atTop := by
  have fiber (i : ι) (z : ZMod (n i)) : (univ.filter (fun y : ZMod (n i) => y+y=z)).card ≤ 2 := by
    simpa using Green33ParitySlides.double_bad (v:=n i) ({z}:Finset (ZMod (n i)))
  simpa only [ZMod.card] using joint_excess_tendsto l B C BB BC 2 fiber growth

#print axioms cyclic_power_budget
#print axioms cyclic_joint_excess_tendsto

end Green33Projection
