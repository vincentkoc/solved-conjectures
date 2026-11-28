import Green33FixedKernelTrimming
import Green33KernelCoverageError
open Finset Filter Green33LayerSlides
open scoped Pointwise Topology
namespace Green33KernelLaw

private theorem pair_limits {ι : Type*} {l : Filter ι} (n : ι → ℕ+) (k : ι → ℕ)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => (k i : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i => (((k i+1).choose 2 : ℕ) : ℝ)/(n i : ℝ)) l (𝓝 1) ∧
    Tendsto (fun i => ((k i).choose 2 : ℝ)/(n i : ℝ)) l (𝓝 1) := by
  obtain ⟨linear,square⟩ := Green33TailEnergy.card_limits n k grow crit
  constructor
  · have h := (square.add linear).div_const 2
    norm_num at h
    apply h.congr
    intro i
    rw [Nat.cast_choose_two,Nat.cast_add_one]
    ring
  · have h := (square.sub linear).div_const 2
    norm_num at h
    apply h.congr
    intro i
    rw [Nat.cast_choose_two]
    ring

theorem fixed_error_tendsto {ι : Type*} {l : Filter ι} (n m : ι → ℕ+) (T : ∀ i, Finset (ZMod (n i)))
    (π : ∀ i, ZMod (n i) →+ ZMod (m i)) (K : ℕ)
    (degree : ∀ i, Fintype.card (π i).ker = K)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1)) :
    Tendsto (fun i => ((((T i).card+1).choose 2 : ℕ) : ℝ)/(n i : ℝ) - 1 +
      2*(1-((T i+T i).card : ℝ)/(n i : ℝ)) +
      2*(omittedPairs (T i) (singleCore (π i) (T i))/(n i : ℝ))) l (𝓝 0) := by
  let B (i : ι) := singleCore (π i) (T i)
  have inc (i : ι) : B i ⊆ T i := filter_subset _ _
  have trim := trim_limit n m T π K (fun i => (degree i).le) grow crit dense
  have bc : Tendsto (fun i => ((B i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)) := by
    have h := crit.sub trim
    rw [sub_zero] at h
    apply h.congr
    intro i
    have count := card_sdiff_add_card_eq_card (inc i)
    have r : (((T i) \ B i).card : ℝ)+(B i).card=(T i).card := by exact_mod_cast count
    change (T i).card/_-(((T i) \ B i).card : ℝ)/_ = _
    rw [← sub_div]
    congr 1
    linarith
  have a := (pair_limits n (fun i => (T i).card) grow crit).1
  have b := (pair_limits n (fun i => (B i).card) grow bc).2
  have o : Tendsto (fun i => omittedPairs (T i) (B i)/(n i : ℝ)) l (𝓝 0) := by
    simpa only [omittedPairs,sub_div,sub_self] using a.sub b
  have err := (((a.sub_const 1).add ((dense.const_sub 1).const_mul 2)).add (o.const_mul 2))
  norm_num at err
  exact err
#print axioms fixed_error_tendsto

/-- At every fixed kernel order, a near-full critical family has a
universal limiting mean under independent translation of quotient layers. -/
theorem fixed_kernel_mean {ι : Type*} {l : Filter ι} (n m : ι → ℕ+) (T : ∀ i, Finset (ZMod (n i)))
    (π : ∀ i, ZMod (n i) →+ ZMod (m i)) (onto : ∀ i, Function.Surjective (π i)) (K : ℕ)
    (degree : ∀ i, Fintype.card (π i).ker = K)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1)) :
    Tendsto (fun i => meanCoverage (π i) (T i)) l (𝓝 (1-(1-1/(K : ℝ))^K)) := by
  let B (i : ι) := singleCore (π i) (T i)
  have inc (i : ι) : B i ⊆ T i := filter_subset _ _
  have err := fixed_error_tendsto n m T π K degree grow crit dense
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ err
  intro i
  simpa only [Real.norm_eq_abs,ZMod.card,degree] using full_mean_error (π i) (onto i) (T i) (B i) (inc i) (core_inj _ _)
#print axioms fixed_kernel_mean
end Green33KernelLaw
