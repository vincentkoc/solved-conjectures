import Green33ViableRowBudget

/-! Characterize near-full mean coverage by the density of full mixed cells. -/
open Finset Filter Green33LayerSlides
open scoped Topology
namespace Green33RobustKernel

/-- At bounded square-root size and bounded kernel order, almost every
target survives independent shifts on average exactly when almost every
quotient row has a single mixed pair filling its entire fibre. -/
theorem mean_full_iff_viable {ι : Type*} {l : Filter ι} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (m : ι → ℕ+) (π : ∀ i, H i →+ ZMod (m i)) (onto : ∀ i, Function.Surjective (π i))
    (T : ∀ i, Finset (H i)) (K : ℕ) (degree : ∀ᶠ i in l, Fintype.card (π i).ker ≤ K)
    (grow : Tendsto (fun i => (m i).val) l atTop) (C : ℝ)
    (budget : ∀ᶠ i in l, ((T i).card : ℝ)/Real.sqrt (m i) ≤ C) :
    Tendsto (fun i => meanCoverage (π i) (T i)) l (𝓝 1) ↔
      Tendsto (fun i => ((viableRows (π i) (T i)).card : ℝ)/(m i : ℝ)) l (𝓝 1) := by
  let v (i : ι) : ℝ := (viableRows (π i) (T i)).card/(m i : ℝ)
  let μ (i : ι) := meanCoverage (π i) (T i)
  have vμ (i : ι) : v i ≤ μ i := viable_lower _ (onto i) _
  have μ1 (i : ι) : μ i ≤ 1 := mean_le_one _ _
  change Tendsto μ l (𝓝 1) ↔ Tendsto v l (𝓝 1)
  constructor
  · intro full
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    have ep : 0 < ε/3 := by positivity
    obtain ⟨R,hR⟩ := exists_nat_gt (C^2/2/(ε/3))
    have tail : C^2/2/((R : ℝ)+1) < ε/3 := by
      apply (div_lt_iff₀ (by positivity : 0 < (R : ℝ)+1)).mpr
      have e := (div_lt_iff₀ ep).mp hR
      linarith
    have mt := (tendsto_natCast_atTop_atTop (R := ℝ)).comp grow
    have lin := (tendsto_const_nhds (f:=l) (x:=C)).div_atTop (Real.tendsto_sqrt_atTop.comp mt)
    have small := lin.eventually (gt_mem_nhds ep)
    have μ0 : Tendsto (fun i => (K : ℝ)^R * (1-μ i)) l (𝓝 0) := by
      simpa only [sub_self,mul_zero] using (full.const_sub 1).const_mul ((K : ℝ)^R)
    filter_upwards [degree,budget,small,μ0.eventually (gt_mem_nhds ep)] with i deg size linear loss
    have mp : 0 < (m i : ℝ) := by exact_mod_cast (m i).property
    have sp := Real.sqrt_pos.mpr mp
    change C/Real.sqrt (m i) < ε/3 at linear
    have k1 : ((T i).card : ℝ)/(m i : ℝ) < ε/3 := by
      rw [← Real.sq_sqrt mp.le, sq, ← div_div]
      exact (div_le_div_of_nonneg_right size sp.le).trans_lt linear
    have q : ((T i).card : ℝ)^2/(2*(m i : ℝ))/((R : ℝ)+1) < ε/3 := by
      have s : (((T i).card : ℝ)/Real.sqrt (m i))^2 ≤ C^2 :=
        pow_le_pow_left₀ (by positivity) size 2
      rw [div_pow,Real.sq_sqrt mp.le] at s
      apply lt_of_le_of_lt _ tail
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_comm (2 : ℝ),←div_div]
      exact div_le_div_of_nonneg_right s (by positivity)
    have charge : (Fintype.card (π i).ker : ℝ)^R*(1-μ i) ≤ (K : ℝ)^R*(1-μ i) := by
      gcongr
      · exact sub_nonneg.mpr (μ1 i)
    have bound := viable_deficit (π i) (onto i) (T i) R
    change 1-v i ≤ _ + _ + _*(1-μ i) at bound
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((vμ i).trans (μ1 i)))]
    change (K : ℝ)^R*(1-μ i) < ε/3 at loss
    linarith
  · intro viable
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le viable tendsto_const_nhds vμ μ1
#print axioms mean_full_iff_viable
end Green33RobustKernel
