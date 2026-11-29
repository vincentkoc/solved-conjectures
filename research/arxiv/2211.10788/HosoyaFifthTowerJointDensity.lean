import HosoyaFifthTowerJointTruncations

/-! A joint limiting density and its consequence for both Hosoya diagonals. -/
namespace Arxiv.«2211.10788».FifthTowerJoint
open Filter Topology PrimaryObstructions
open scoped Classical
noncomputable section

private theorem mass_limit : Tendsto totalMass atTop (𝓝 (287/744)) := by
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/125:ℝ)) (by norm_num)
  have h := (tendsto_const_nhds (x:=(13/36:ℝ))).add ((tendsto_const_nhds (x:=(55/2232:ℝ))).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub geo))
  convert h using 1 <;> first | rfl | norm_num

theorem all_of_single_density (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem)
    (single : Tendsto (share (towerFailure {FifthTower.five})) atTop (𝓝 (5/124))) :
    Tendsto (share allTests) atTop (𝓝 (287/744)) := by
  have old (r : ℕ) : Tendsto (share (FifthTower.trunc r)) atTop (𝓝 (FifthTower.finiteMass r)) := by
    have h := finite_density_of_pit {FifthTower.five} r pit
    rwa [FifthTower.finite_value pit] at h
  have singleMass : Tendsto FifthTower.finiteMass atTop (𝓝 (5/124)) := by
    have geo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/125:ℝ)) (by norm_num)
    change Tendsto (fun r : ℕ => (5/124:ℝ)*(1-(1/125)^r)) atTop (𝓝 (5/124))
    simpa only [sub_zero,mul_one] using
      (tendsto_const_nhds (x:=(5/124:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub geo)
  have upperLim : Tendsto (fun r => totalMass r+(5/124-FifthTower.finiteMass r)) atTop (𝓝 (287/744)) := by
    simpa only [sub_self,add_zero] using mass_limit.add ((tendsto_const_nhds (x:=(5/124:ℝ))).sub singleMass)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr⟩ := (mass_limit.eventually_const_lt ha).exists
    filter_upwards [(combined_of_pit pit r).eventually_const_lt hr] with X hX
    exact hX.trans_le (transfer r X).1
  · intro b hb
    obtain ⟨r,hr⟩ := (upperLim.eventually_lt_const hb).exists
    filter_upwards [((combined_of_pit pit r).add (single.sub (old r))).eventually_lt_const hr] with X hX
    exact (transfer r X).2.trans_lt hX

theorem excludes {p : ℕ} (hp : p.Prime) (h : allTests p) : CubicDensity.missesBoth p := by
  rcases h with old|⟨l,_,e,_,bad⟩
  · exact QuarticTests.combined_excludes hp old
  · obtain ⟨up,down⟩ := fails_excludes hp bad
    exact fun n => ⟨up n,down n⟩

#print axioms all_of_single_density
#print axioms excludes
end
end Arxiv.«2211.10788».FifthTowerJoint
