import ThetaGapSpectralDigits

/-! Congruence levels that recover the whole original prime variance. -/
namespace Arxiv.«2501.03234».ThetaGapVarianceExhaustion
open Filter Finset ThetaNaturalPrimeMeans ThetaSpectralVariance ThetaFiniteProjection
open ThetaLevelCoefficients ThetaGapSpectralDigits ThetaCharacterPrimeMeans
open scoped Topology
noncomputable section

theorem criterion {m : ℕ → ℕ} [∀ j,NeZero (m j)] {V : ℝ}
    (hV : Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 V)) (hAP : ProgressionMangoldt) :
    Tendsto (fun j => energy (m j)) atTop (𝓝 V) ↔ ∀ q : ℕ,Odd q → ∀ᶠ j in atTop,q∣m j := by
  classical
  have H := parseval hV hAP
  constructor
  · intro h
    apply ThetaModelPeriods.odd_moduli_of_powers
    intro p hp ho k
    obtain ⟨u,hu,hmass⟩ := witness hAP hp ho k
    filter_upwards [h.eventually_const_lt (show V-u.mass<V by linarith)] with j hj
    by_contra hmiss
    have hn : u∉modesAt (m j) := fun hh => hmiss (hu ▸ (mem_modesAt u).mp hh)
    have hh : ∑ i∈insert u (modesAt (m j)),i.mass≤∑' i : Mode,i.mass := H.summable.sum_le_tsum (insert u (modesAt (m j))) (fun _ _ => sq_nonneg _)
    rw [sum_insert hn,sum_modes _ hAP,H.tsum_eq] at hh
    linarith
  · intro h
    apply tendsto_order.mpr
    refine ⟨?_,fun b hb => .of_forall (fun j => (energy_le hV hAP).trans_lt hb)⟩
    intro a ha
    obtain ⟨s,hs⟩ := (H.eventually_const_lt ha).exists
    let t := s.filter (fun u => u.mass≠0)
    have he : ∑ u∈t,u.mass=∑ u∈s,u.mass := by
      apply sum_subset (filter_subset ..)
      intro u hu hno
      by_contra hn
      exact hno (mem_filter.mpr ⟨hu,hn⟩)
    have each (u : Mode) (hu : u∈t) : ∀ᶠ j in atTop,u.modulus∣m j :=
      h _ (supported u (mem_filter.mp hu).2).1
    filter_upwards [(eventually_all_finset t).mpr each] with j hj
    rw [←sum_modes (m j) hAP]
    have sub : t ⊆ modesAt (m j) := fun u hu => (mem_modesAt u).mpr (hj u hu)
    exact lt_of_lt_of_le (he ▸ hs : a<∑ u∈t,u.mass)
      (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg _))

#print axioms criterion
end
end Arxiv.«2501.03234».ThetaGapVarianceExhaustion
