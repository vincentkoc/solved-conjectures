import CunninghamSeriesFiniteExpansion

/-! Between x and 2x the logarithmic weights differ by at most log 2.
Consequently a dyadic counting density is also the density in logarithmic weight. -/
namespace CunninghamChain.SeriesDeficit
open Filter Finset Real
open scoped Topology Classical
noncomputable section

def artinPrimes (x : ℝ) : Finset ℕ :=
  (⌊x⌋₊.primesLE).filter fun p => 2<p ∧ orderOf (2:ZMod p)=p-1

theorem artin_primes_mono : Monotone artinPrimes := by
  intro x y h p hp
  obtain ⟨pm,ord⟩ := mem_filter.mp hp
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pm
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le.trans (Nat.floor_le_floor h),pr⟩,ord⟩

theorem theta_real_eq (x : ℝ) : primitiveTheta ⌊x⌋₊=∑ p∈artinPrimes x,log p := by
  simp only [primitiveTheta,artinPrimes,sum_filter,artinLog]

theorem theta_real_mono : Monotone (fun x : ℝ => primitiveTheta ⌊x⌋₊) := by
  intro x y h
  change primitiveTheta ⌊x⌋₊ ≤ primitiveTheta ⌊y⌋₊
  rw [theta_real_eq,theta_real_eq]
  exact sum_le_sum_of_subset_of_nonneg (artin_primes_mono h) fun p hp _ =>
    log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le)

theorem theta_real_nonneg (x : ℝ) : 0≤primitiveTheta ⌊x⌋₊ := by
  rw [theta_real_eq]
  exact sum_nonneg fun p hp => log_nonneg
    (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le)

def artinBand (x : ℝ) := artinPrimes (2*x) \ artinPrimes x

theorem theta_dyadic_bounds {x : ℝ} (hx : 1<x) :
    (artinBand x).card*log x ≤ primitiveTheta ⌊2*x⌋₊-primitiveTheta ⌊x⌋₊ ∧
    primitiveTheta ⌊2*x⌋₊-primitiveTheta ⌊x⌋₊ ≤ (artinBand x).card*log (2*x) := by
  have ab := artin_primes_mono (show x≤2*x by linarith)
  have val (p : ℕ) (hp : p∈artinBand x) : x<(p:ℝ) ∧ (p:ℝ)≤2*x := by
    obtain ⟨upper,lower⟩ := mem_sdiff.mp hp
    obtain ⟨pm,ord⟩ := mem_filter.mp upper
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pm
    refine ⟨lt_of_not_ge fun h => lower (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor h,pr⟩,ord⟩),?_⟩
    exact (Nat.cast_le.mpr le).trans (Nat.floor_le (by linarith))
  rw [theta_real_eq,theta_real_eq,←sum_sdiff_eq_sub ab]
  change (artinBand x).card*log x≤∑ p∈artinBand x,log p ∧
    (∑ p∈artinBand x,log p)≤(artinBand x).card*log (2*x)
  constructor
  · simpa using sum_le_sum (s:=artinBand x) (fun p hp => log_le_log (by linarith) (val p hp).1.le)
  · simpa using sum_le_sum (s:=artinBand x) (fun p hp =>
      log_le_log (by linarith [(val p hp).1]) (val p hp).2)

theorem dyadic_theta_of_count {δ : ℝ} (hc : Tendsto (fun x : ℝ =>
    ((artinBand x).card:ℝ)/(x/log x)) atTop (𝓝 δ)) :
    Tendsto (fun x : ℝ => (primitiveTheta ⌊2*x⌋₊-primitiveTheta ⌊x⌋₊)/x) atTop (𝓝 δ) := by
  have small : Tendsto (fun x : ℝ => log 2/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ub := hc.mul ((tendsto_const_nhds (x:=(1:ℝ))).add small)
  rw [add_zero,mul_one] at ub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc ub
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have h := div_le_div_of_nonneg_right (theta_dyadic_bounds hx).1 (by linarith : 0≤x)
    simpa only [div_div_eq_mul_div] using h
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have h := div_le_div_of_nonneg_right (theta_dyadic_bounds hx).2 (by linarith : 0≤x)
    rw [log_mul (by norm_num) (by linarith)] at h
    refine h.trans_eq ?_
    field_simp [(log_pos hx).ne'];ring

#print axioms theta_dyadic_bounds
#print axioms dyadic_theta_of_count
end
end CunninghamChain.SeriesDeficit
