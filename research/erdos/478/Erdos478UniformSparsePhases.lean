import Erdos478PhaseTailEnvelope

/-! # Uniform scarcity and complete exclusion of low-entropy factorial classes -/
namespace Erdos478.SpacedPhases
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The asymptotic upper coefficient can be chosen arbitrarily close to one. -/
theorem uniform_tail {β ε : ℝ} (hb : 0≤β) (he : 0<ε) :
    ∃ T : ℝ,∀ p b h m : ℕ,p.Prime → 0<m → b+h≤p → T≤(h:ℝ)/m →
      let r := (h:ℝ)/m
      ((lowOffsets p b h m (β*log r)).card:ℝ)/m ≤ (1+ε)*r^(2*β-1) := by
  have ev := (tailFactor_tends_one β).eventually_lt_const (show (1:ℝ)<1+ε by linarith)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ev
  refine ⟨max 4 B,fun p b h m hp hm fit large => ?_⟩
  let r := (h:ℝ)/m
  have big : 4≤r := (le_max_left ..).trans large
  have bd : tailFactor β r<1+ε := hB _ ((le_max_right ..).trans large)
  exact (phase_tail hp hm fit hb big).trans (mul_le_mul_of_nonneg_right bd.le
    (rpow_nonneg (by linarith : 0≤r) _))

/-- At a threshold below one half of the logarithm of class size, the proportion tends to zero. -/
theorem almost_every_class {β ε : ℝ} (hb : 0≤β) (half : β<1/2) (he : 0<ε) :
    ∃ T : ℝ,∀ p b h m : ℕ,p.Prime → 0<m → b+h≤p → T≤(h:ℝ)/m →
      let r := (h:ℝ)/m
      ((lowOffsets p b h m (β*log r)).card:ℝ)/m < ε := by
  have decay : Tendsto (fun r : ℝ => r^(2*β-1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using (tendsto_rpow_neg_atTop (by linarith : 0<1-2*β))
  have ev := ((tailFactor_tends_one β).mul decay).eventually_lt_const
    (show 1*(0:ℝ)<ε by simpa using he)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ev
  refine ⟨max 4 B,fun p b h m hp hm fit large => ?_⟩
  exact (phase_tail hp hm fit hb ((le_max_left ..).trans large)).trans_lt
    (hB _ ((le_max_right ..).trans large))

/-- Even a single bad class is excluded when the real-valued bound on their number falls below one. -/
theorem every_class {p b h m : ℕ} (hp : p.Prime) (hm : 0<m) (fit : b+h≤p) {β : ℝ}
    (hb : 0≤β) (size : 4≤(h:ℝ)/m)
    (small : let r := (h:ℝ)/m; m*(tailFactor β r*r^(2*β-1))<1) :
    ∀ a<m, β*log ((h:ℝ)/m)<fullEntropy p b h m ((b+a)%m) := by
  intro a ha
  by_contra! low
  let r := (h:ℝ)/m
  let S := lowOffsets p b h m (β*log r)
  have mem : a∈S := mem_filter.mpr ⟨mem_range.mpr ha,low⟩
  have card : (1:ℝ)≤S.card := by exact_mod_cast card_pos.mpr ⟨a,mem⟩
  have key := (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<m)).mp (phase_tail hp hm fit hb size)
  change (S.card:ℝ)≤(tailFactor β r*r^(2*β-1))*m at key
  change m*(tailFactor β r*r^(2*β-1))<1 at small
  linarith only [card,key,small]

/-- Full positive-index interval with the identical factorial and modulus used in the pinned host. -/
theorem canonical_tail {p m : ℕ} (hp : p.Prime) (hm : 0<m) {β : ℝ} (hb : 0≤β)
    (size : 4≤((p-1:ℕ):ℝ)/m) :
    let r := ((p-1:ℕ):ℝ)/m
    (((range m).filter fun a =>
      SampleEntropy.entropy ((Ico 1 p).filter (fun n => n%m=(1+a)%m)) (fun n => n.factorial%p)≤
        β*log r).card:ℝ)/m ≤ tailFactor β r*r^(2*β-1) := by
  have fit : 1+(p-1)=p := by have := hp.two_le;omega
  simpa only [lowOffsets,fullEntropy,WeightedInformation.part,fit] using
    phase_tail (b:=1) hp hm fit.le hb size

#print axioms uniform_tail
#print axioms almost_every_class
#print axioms every_class
#print axioms canonical_tail
end
end Erdos478.SpacedPhases
