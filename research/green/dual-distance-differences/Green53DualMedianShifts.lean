import Green53DualDirectionalRates

/-! # A finite dual distance threshold for uniform pair counts at the median -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53DirectionalPairs
open scoped Classical
variable (I:Type*) [Fintype I] [DecidableEq I]

theorem profile_test {ε:ℝ} (ep:0<ε) : ∃ d N:ℕ,∀ n≥N,
    ∀ b:I→V (Fin n)≃ₗ[F]V (Fin n),frameRelations b d →
    ∀ (c:I→V (Fin n)) (y:V (Fin n)),
      |medianFraction b c y-∏ i,directionFactor (flippedRate b y i)|<ε := by
  classical
  by_contra! fail
  choose m large b free c y bad using fun k:ℕ=>fail k k
  have grow : Tendsto m atTop atTop :=
    tendsto_atTop_atTop.mpr fun k=> ⟨k,fun n hn=>hn.trans (large n)⟩
  let u (k:ℕ) := flippedRate (b k) (y k)
  have inside (k:ℕ) : u k∈Set.univ.pi (fun _ : I=>Set.Icc (0:ℝ) 1) := fun i _=>rate_bounds _ _ i
  obtain ⟨v,hv,g,hg,limit⟩ := (isCompact_univ_pi (fun _ : I=>isCompact_Icc (α:=ℝ))).tendsto_subseq inside
  have condition : ∀ d,∀ᶠ n in atTop,frameRelations (b (g n)) d := by
    intro d
    filter_upwards [hg.tendsto_atTop.eventually_ge_atTop d] with n hn T live size
    exact free (g n) T live (size.trans hn)
  have coord (i:I) : Tendsto (fun n=>flippedRate (b (g n)) (y (g n)) i) atTop (𝓝 (v i)) :=
    (continuous_apply i).continuousAt.tendsto.comp limit
  have pred := Green53DualDistancePairs.fixed_rates (m ∘ g) (grow.comp hg.tendsto_atTop)
    (fun n=>b (g n)) (fun n=>c (g n)) (fun n=>y (g n)) condition v
    (fun i=>(hv i (Set.mem_univ _)).1) (fun i=>(hv i (Set.mem_univ _)).2) coord
  have cont : Continuous directionFactor := by unfold directionFactor;fun_prop
  have prodlim := tendsto_finsetProd (f:=fun i n=>directionFactor (flippedRate (b (g n)) (y (g n)) i))
    univ (fun i _=>cont.continuousAt.tendsto.comp (coord i))
  have diff := pred.sub prodlim
  rw [sub_self] at diff
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp diff) ε ep).exists
  exact (not_lt_of_ge (bad (g n))) (by simpa [Real.dist_eq] using hn)

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.profile_test
