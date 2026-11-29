import ThetaPrimeClassLawDistance
import ThetaPrimeClassTransport

/-! The Lévy–Prokhorov upper radius has exact cube-root scale at large prime moduli. -/
namespace Arxiv.«2501.03234».ThetaPrimeClassDistanceScale
open Filter Topology Real ThetaPrimeAmplitudeLimit ThetaPrimeDivisibleMass ThetaPrimeClassLawDistance
noncomputable section

theorem nonnegative (q : ℕ) : 0 ≤ multipleMass q := tsum_nonneg (fun _ => ThetaConductorTailMeanTransfer.energy_nonneg _)

theorem scaled : Tendsto (fun q : ℕ => root (q:ℝ)*bound q) primes (𝓝 (root constantSum)) := by
  have R := ThetaPrimeConductorLimit.ratio.inv₀ (by norm_num : (1:ℝ)≠0)
  simp only [inv_one] at R
  have H := R.mul ThetaPrimeDivisibleMass.original
  rw [one_mul] at H
  have h₁ : Tendsto (fun q : ℕ => (q:ℝ)*((q.totient:ℝ)*multipleMass q)) primes (𝓝 constantSum) := by
    apply H.congr'
    rw [Filter.EventuallyEq,primes,eventually_inf_principal]
    filter_upwards with q hq
    change (((q:ℝ)/q.totient)⁻¹)*((q:ℝ)^2*multipleMass q)=_
    rw [inv_div];field_simp [Nat.cast_ne_zero.mpr hq.ne_zero]
  have h₂ : Tendsto (fun q : ℕ => (q:ℝ)*multipleMass q) primes (𝓝 0) := by
    have U := (tendsto_natCast_atTop_atTop (R:=ℝ)).mono_left (show primes ≤ atTop from inf_le_left)
    apply (ThetaPrimeDivisibleMass.original.div_atTop U).congr'
    rw [Filter.EventuallyEq,primes,eventually_inf_principal]
    filter_upwards with q hq
    change (q:ℝ)^2*multipleMass q/q=_
    field_simp [Nat.cast_ne_zero.mpr hq.ne_zero]
  have T := (continuous_root.continuousAt.tendsto.comp h₁).add (continuous_root.continuousAt.tendsto.comp h₂)
  rw [show root 0=0 from Real.zero_rpow (by norm_num),add_zero] at T
  apply T.congr;intro q
  change root ((q:ℝ)*((q.totient:ℝ)*multipleMass q))+root ((q:ℝ)*multipleMass q)=_
  rw [bound,mul_add];unfold root
  rw [Real.mul_rpow (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (nonnegative q)),
    Real.mul_rpow (Nat.cast_nonneg q) (nonnegative q)]

theorem small : Tendsto bound primes (𝓝 0) := by
  have U : Tendsto (fun q : ℕ => root (q:ℝ)) primes atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (3:ℝ)⁻¹)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left inf_le_left
  apply (scaled.div_atTop U).congr'
  rw [Filter.EventuallyEq,primes,eventually_inf_principal]
  filter_upwards with q hq
  change (root (q:ℝ)*bound q)/root (q:ℝ)=bound q
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq.pos) _).ne'

#print axioms scaled
#print axioms small
end
end Arxiv.«2501.03234».ThetaPrimeClassDistanceScale
