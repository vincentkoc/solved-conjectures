import Erdos722SteinerSubgroupOscillation

/-! # Realizing every feasible limiting-profile stratum by a minimum-edit Steiner filling -/

namespace Erdos722.SlopeLimit
open Finset SlopeCensus FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- Every feasible tuple occurs on the actual four-fibre quadruple systems.
The displayed edit cost is attained for this full point group. -/
theorem minimum_filling (k t u v w h d : ℕ) (hd : 3≤d) (dim : ambient k t u v w h=d)
    (g : Gauge d) (off : BlockOffsets (cubeRule d)) :
    let q : Key := (k,u+h,v+h,w+h,h)
    ∃ (H : Attainable hd g off) (b : AllFillings d),
      groupKey hd g off H=q ∧ (design d hd b).IsBlockDesign 3 4 ∧
      automorphisms (design d hd b)=H.1 ∧
      H.1.relIndex (automorphisms (design d hd (cosets g off)))=2^rankKey q ∧
      (changed (cosets g off) b).card=costKey q ∧
      ∀ c : AllFillings d, automorphisms (design d hd c)=H.1 → costKey q≤(changed (cosets g off) c).card := by
  let q : Key := (k,u+h,v+h,w+h,h)
  obtain ⟨H,key⟩ := profile_realized k t u v w h d hd dim g off
  obtain ⟨index,least⟩ := group_geometry hd g off H
  rw [key] at index least
  obtain ⟨b,cost,group⟩ := least.1
  exact ⟨H,b,key,(design_rank ..).1,group,index,cost,fun c eq => least.2 ⟨c,rfl,eq⟩⟩

#print axioms minimum_filling
end
end Erdos722.SlopeLimit