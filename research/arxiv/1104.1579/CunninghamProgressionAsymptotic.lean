import CunninghamMovingSieveBounds

/-! Relative asymptotics for every fixed reduced prime progression and
every divergent subpower cutoff. The normalization is the exact local product. -/
namespace CunninghamChain.PrimeModulusSieve
open Filter Finset Real PrimeSeedSieve
open scoped Topology
noncomputable section

theorem ratio_close {N Y δ η : ℝ} (yp : 0<Y) (dp : 0≤δ) (half : δ≤1/2)
    (below : (1-δ-η)*Y≤N) (above : (1-δ)*(N-η*Y)≤Y) :
    |N/Y-1|≤2*δ+η := by
  have keep : 0<1-δ := by linarith
  have lo := (le_div_iff₀ yp).mpr below
  have up : N/Y ≤ 1/(1-δ)+η := by
    apply (div_le_iff₀ yp).mpr
    rw [add_mul,one_div,inv_mul_eq_div]
    linarith only [(le_div_iff₀ keep).mpr (by simpa [mul_comm] using above : (N-η*Y)*(1-δ)≤Y)]
  have reciprocal : 1/(1-δ) ≤ 1+2*δ := (div_le_iff₀ keep).mpr (by
    nlinarith only [mul_nonneg dp (by linarith : 0≤1-2*δ)])
  exact abs_le.mpr ⟨by linarith only [lo,dp],by linarith only [up,reciprocal]⟩

theorem progression_asymptotic {z : ℕ → ℕ} (sub : Subpower z) (bv : BombieriVinogradov)
    {H k W : ℕ} (hH : 1<H) (hkH : 2*k≤H) (wide : 8*k^2≤H) (wp : 0<W)
    (a : ZMod W) (unit : IsUnit a) (away : ∀ q, q.Prime → H<q → W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q)) (width : ∀ q, q.Prime → H<q → (B q).card≤k)
    (hu : ∀ q, q.Prime → H<q → ∀ b∈B q, IsUnit b) :
    Tendsto (fun x : ℕ => ((partialSurvivors x H (z x) W a B).card:ℝ)/progressionMass x H (z x) W B)
      atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have decay : Tendsto bandError atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_const (1/2)
    change Tendsto (fun t : ℕ => 1/(2:ℝ)^(t+1)) atTop (𝓝 0)
    simpa only [bandError,pow_succ,one_div,mul_inv_rev,inv_pow,mul_comm,zero_mul] using h
  obtain ⟨t,ht⟩ := (decay.eventually_lt_const (by linarith : 0<ε/4)).exists
  have est := moving_bounds sub bv hH hkH wide wp a unit away B width hu t (by linarith : 0<ε/4)
  filter_upwards [est] with x h
  have close := ratio_close h.1 (bandError_bounds t).1.le (bandError_bounds t).2 h.2.1 h.2.2
  rw [Real.dist_eq]
  exact close.trans_lt (by linarith only [ht,pos])

#print axioms progression_asymptotic
end
end CunninghamChain.PrimeModulusSieve
