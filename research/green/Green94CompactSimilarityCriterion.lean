import Green94DyadicGapUnion
import FormalConjectures.GreensOpenProblems.«94»

/-! A compact set of positive measure with finite complementary-gap entropy
contains the one-based or zero-based dyadic pattern at every sufficiently small
signed scale. Its admissible centers recover its full measure in the limit. -/

open Set MeasureTheory Filter Topology Green94DyadicGapEntropy Green94DyadicGapUnion

namespace Green94CompactSimilarityCriterion

theorem remaining_measurable {ι : Type*} [Countable ι] (u l : ι → ℝ) : MeasurableSet (remaining u l) :=
  measurableSet_Icc.diff (MeasurableSet.iUnion (fun _ => measurableSet_Ioo))

theorem center_measurable {K : Set ℝ} (hk : MeasurableSet K) (a : ℝ) : MeasurableSet (centers K a) := by
  have eq : centers K a=K ∩ ⋂ n, (fun x : ℝ => x+shift a n) ⁻¹' K := by ext x; simp [centers]
  rw [eq]
  exact hk.inter (MeasurableSet.iInter (fun n => (continuous_id.add continuous_const).measurable hk))

theorem center_deficit {ι : Type*} [Countable ι] (u l : ι → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hl' : ∀ j, l j ≤ 1) (hs : Summable (fun j => entropy (l j))) {a : ℝ} (ha : |a| ≤ 1) :
    volume.real (remaining u l)-volume.real (centers (remaining u l) a) ≤
      |a|+∑' j,cost |a| (l j) := by
  have hcost (j : ι) : 0 ≤ cost |a| (l j) := nonneg (abs_nonneg a) (hl j)
  have sumc := Summable.of_nonneg_of_le hcost (fun j => entropy_bound_zero (abs_nonneg a) ha (hl j) (hl' j)) hs
  have finite : volume (remaining u l) ≠ ⊤ := measure_ne_top_of_subset (μ:=volume) (s:=Icc (0:ℝ) 1)
    (fun _ h => h.1) (by simp)
  have sub : centers (remaining u l) a ⊆ remaining u l := fun _ h => h.1
  have q := loss_bound u l hl a
  rw [← ENNReal.ofReal_tsum_of_nonneg hcost sumc,← ENNReal.ofReal_add (abs_nonneg _) (tsum_nonneg hcost)] at q
  have t := ENNReal.toReal_mono ENNReal.ofReal_ne_top q
  rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (tsum_nonneg hcost))] at t
  rw [← measureReal_sdiff sub (center_measurable (remaining_measurable u l) a) finite]
  exact t

theorem full_measure_limit {ι : Type*} [Countable ι] (u l : ι → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hl' : ∀ j, l j ≤ 1) (hs : Summable (fun j => entropy (l j))) :
    Tendsto (fun a : ℝ => volume.real (centers (remaining u l) a)) (𝓝 0) (𝓝 (volume.real (remaining u l))) := by
  let K := remaining u l
  have finite : volume K ≠ ⊤ := measure_ne_top_of_subset (μ:=volume) (s:=Icc (0:ℝ) 1) (fun _ h => h.1) (by simp)
  have hn (a : ℝ) : 0 ≤ volume.real K-volume.real (centers K a) :=
    sub_nonneg.mpr (measureReal_mono (fun _ h => h.1) finite)
  have habs : Tendsto (fun a : ℝ => |a|) (𝓝 0) (𝓝 0) := by simpa using continuous_abs.tendsto (0:ℝ)
  have hi := habs.add (total_tends_zero l hl hl' hs)
  rw [zero_add] at hi
  have hdef : Tendsto (fun a : ℝ => volume.real K-volume.real (centers K a)) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hn) _ hi
    filter_upwards [habs.eventually_lt_const zero_lt_one] with a h
    exact center_deficit u l hl hl' hs h.le
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x:=volume.real K)).sub hdef

theorem dyadic_copies {ι : Type*} [Countable ι] (u l : ι → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hl' : ∀ j, l j ≤ 1) (hs : Summable (fun j => entropy (l j))) (hpos : 0 < volume.real (remaining u l)) :
    ∀ᶠ a : ℝ in 𝓝 0, ∃ b ∈ remaining u l, ∀ n : ℕ, a*(1/2^n)+b ∈ remaining u l := by
  filter_upwards [(full_measure_limit u l hl hl' hs).eventually_const_lt hpos] with a h
  have ne : (centers (remaining u l) a).Nonempty := by
    by_contra! emp
    rw [emp] at h
    simp at h
  obtain ⟨x,hx⟩ := ne
  refine ⟨x,hx.1,fun n => ?_⟩
  simpa only [shift,one_div,inv_pow,add_comm] using hx.2 n

theorem divergent_of_avoids {ι : Type*} [Countable ι] (u l : ι → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hl' : ∀ j, l j ≤ 1) (hpos : 0 < volume (remaining u l))
    (avoid : ¬ ∃ a b : ℝ, a ≠ 0 ∧ ∀ n : ℕ, a*(1/2^n)+b ∈ remaining u l) :
    ¬ Summable (fun j => entropy (l j)) := by
  intro hs
  have finite : volume (remaining u l) ≠ ⊤ := measure_ne_top_of_subset (μ:=volume) (s:=Icc (0:ℝ) 1)
    (fun _ h => h.1) (by simp)
  have hp : 0 < volume.real (remaining u l) := ENNReal.toReal_pos hpos.ne' finite
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨n,b,_,hb⟩ := (small.eventually (dyadic_copies u l hl hl' hs hp)).exists
  exact avoid ⟨(1/2:ℝ)^n,b,by positivity,hb⟩

end Green94CompactSimilarityCriterion
