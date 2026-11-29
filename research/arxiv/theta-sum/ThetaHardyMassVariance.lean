import ThetaHardyCountVariance

/-! The finite interval endpoint for reciprocal label mass costs a squared harmonic factor. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyMassVariance
open ThetaHardyLabelAbel ThetaHardyLabelMoment ThetaPeriodMeans ThetaRowCorrelations

lemma row_abs (d K n : ℕ) : |row d K n|≤(harmonic K:ℝ) := by
  unfold row harmonic
  push_cast
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro u _
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤((u:ℝ)+1)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (ThetaHardyWedgeCounts.wave_small n d (u+1))

theorem finite : ∃ C : ℝ,0≤C ∧ ∀ Q H X : ℕ,
    (∑ n∈range X,(weighted Q H n)^2)≤C*X+2*((Q:ℝ)*(harmonic H:ℝ))^2 := by
  obtain ⟨C,hC,est⟩ := weighted_complete
  refine ⟨C,hC,?_⟩
  intro Q H X
  let P := Q.factorial*Q.factorial
  have hp : 0<P := Nat.mul_pos Q.factorial_pos Q.factorial_pos
  have fac (d) (hd : d∈Icc 2 Q) : d∣Q.factorial :=
    Nat.dvd_factorial (by have := (mem_Icc.mp hd).1; omega) (mem_Icc.mp hd).2
  have moment := est Q H P hp (fun d hd => (fac d hd).trans (Nat.dvd_mul_right ..))
  let M (d : ℕ) := (harmonic H:ℝ)/d
  have hb (d n : ℕ) : |mass d H n|≤M d := by
    rw [mass,abs_mul,abs_of_nonneg (by positivity : 0≤1/(d:ℝ))]
    have r := (row_abs d (H/d) n).trans (ThetaReciprocalBlocks.harmonic_mono_real (Nat.div_le_self H d))
    simpa [M,div_eq_inv_mul] using mul_le_mul_of_nonneg_left r (by positivity : 0≤1/(d:ℝ))
  have endpoint := ThetaHardyPeriodEndpoint.square (Icc 2 Q) id (fun d => mass d H) M hp
    (fun d hd => by have := (mem_Icc.mp hd).1; change 0<d; omega)
    (fun d hd e he => Nat.mul_dvd_mul (fac d hd) (fac e he))
    (fun d _ n => congrArg (fun x : ℝ => (1/d)*x) (row_onMod d (H/d) n)) (fun d _ => hb d) X
  change (∑ n∈range X,(weighted Q H n)^2)≤(X:ℝ)*mean P (fun n => (weighted Q H n)^2)+
    2*(∑ d∈Icc 2 Q,(d:ℝ)*M d)^2 at endpoint
  have size : (∑ d∈Icc 2 Q,(d:ℝ)*M d)≤(Q:ℝ)*(harmonic H:ℝ) := by
    have row (d) (hd : d∈Icc 2 Q) : (d:ℝ)*M d=(harmonic H:ℝ) := by
      have pos : 0<d := by have := (mem_Icc.mp hd).1; omega
      dsimp [M]; field_simp
    rw [sum_congr rfl row,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by simpa [harmonic] using ThetaReciprocalBlocks.harmonic_mono_real (Nat.zero_le H))
    exact_mod_cast (show (Icc 2 Q).card≤Q by simp [Nat.card_Icc])
  have mp (d : ℕ) : 0≤M d := div_nonneg (by simpa [harmonic] using ThetaReciprocalBlocks.harmonic_mono_real (Nat.zero_le H)) (Nat.cast_nonneg d)
  apply endpoint.trans
  rw [mul_comm C]
  gcongr <;> first | positivity | exact sum_nonneg (fun d _ => mul_nonneg (Nat.cast_nonneg _) (mp d))

end Arxiv.«2501.03234».ThetaHardyMassVariance
#print axioms Arxiv.«2501.03234».ThetaHardyMassVariance.finite
