import ThetaPrimeConductorLimit
import ThetaSelectedPrimeReciprocal
import ThetaWeightedTailComparison

/-! Distribution of the prime-conductor variance tail across fixed reduced residue classes. -/
namespace Arxiv.«2501.03234».ThetaPrimeConductorProgressions
open Finset Filter Real Topology ThetaAllConductorEnergy ThetaNaturalPrimeMeans ThetaPrimeAmplitudeLimit
open ThetaSelectedPrimeReciprocal ThetaReciprocalTailAbel ThetaLogTailWindow
noncomputable section

theorem relative {K : ℝ} (H : Tendsto (fun p : ℕ => (p:ℝ)^2*energy p) primes (𝓝 K)) :
    Tendsto (fun p : ℕ => energy p/w p) primes (𝓝 K) := by
  have h₁ : Tendsto (fun p : ℕ => 1+(p:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have hh := (h₁.mono_left (show primes  ≤  atTop from inf_le_left)).mul H
  simp only [one_mul] at hh
  apply hh.congr'
  rw [Filter.EventuallyEq,primes,eventually_inf_principal]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
  intro _
  have hr := Nat.cast_pos (α:=ℝ).mpr hp
  change (1+(p:ℝ)⁻¹)*((p:ℝ)^2*energy p)=energy p/w p
  unfold w;field_simp

theorem selected_tail {K L : ℝ} (L₀ : 0 ≤ L)
    (H : Tendsto (fun p : ℕ => (p:ℝ)^2*energy p) primes (𝓝 K))
    (P : ℕ → Prop) (hP : Tendsto (fun n : ℕ => selectedPsi P n/n) atTop (𝓝 L)) :
    Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (selected P energy) Y) atTop (𝓝 (K*L)) := by
  classical
  let u := selected P w
  let z := selected P energy
  have hu (n) : 0  ≤  u n := by dsimp [u,selected];split  <;> simp [ThetaReciprocalTailAbel.nonneg]
  have hz (n) : 0  ≤  z n := by
    dsimp [z,selected];split
    · unfold energy
      split
      · exact le_refl _
      · exact sum_nonneg (fun _ _ => sq_nonneg _)
    · exact le_refl _
  have near (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n : ℕ in atTop,|z n-K*u n|  ≤  δ*u n := by
    have t := Metric.tendsto_nhds.mp (relative H) δ hd
    rw [primes,eventually_inf_principal] at t
    filter_upwards [t] with n ht
    by_cases hp : n.Prime ∧ P n
    · have h := ht hp.1
      have hpos := Nat.cast_pos (α:=ℝ).mpr hp.1.pos
      have wpos : 0 < w n := by unfold w;positivity
      change |energy n/w n-K| < δ at h
      simp only [u,z,selected,if_pos hp]
      calc _ = |(energy n/w n-K)*w n| := by congr 1;field_simp
           _  ≤  _ := by rw [abs_mul,abs_of_pos wpos];gcongr
    · simp [u,z,selected,hp]
  have hs : Summable u := summable_selected summable_w
  have hz' : Summable z := by
    apply Summable.of_norm_bounded_eventually_nat (hs.mul_left (K+1))
    filter_upwards [near 1 zero_lt_one] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (hz n)]
    linarith only [(abs_le.mp hn).2]
  apply ThetaWeightedTailComparison.transfer hu hs hz' _ near (ThetaSelectedPrimeReciprocal.original P L₀ hP)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with Y hY
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hY))

theorem original (hAP : ProgressionMangoldt) : ∃ K : ℝ,1/32768  ≤  K ∧
    Tendsto (fun p : ℕ => (p:ℝ)^2*energy p) primes (𝓝 K) ∧
    ∀ {m a : ℕ},1 ≤ m → a.Coprime m → a < m →
      Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (selected (fun q => q%m=a) energy) Y)
        atTop (𝓝 (K/m.totient)) := by
  obtain ⟨K,hK,H⟩ := ThetaPrimeConductorLimit.original
  refine ⟨K,hK,H,?_⟩
  intro m a hm ha hlt
  simpa only [mul_one_div] using selected_tail (show 0 ≤ 1/(m.totient:ℝ) by positivity) H (fun q => q%m=a) (hAP hm ha hlt)

#print axioms relative
#print axioms selected_tail
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeConductorProgressions
