import ThetaHardyHarmonicEndpoint

/-! The non-axis signed reciprocal mass has bounded mean square at a square-root cutoff. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardySignedTailMoment
open ThetaHardyLabelAbel ThetaHardyLabelMoment ThetaPeriodMeans ThetaRowCorrelations ThetaHardyHarmonicEndpoint

theorem finite : ∃ C : ℝ,0≤C ∧ ∀ H X : ℕ,
    (∑ n∈range X,(weighted H H n)^2)≤C*X+2*((H:ℝ)*majorant)^2 := by
  obtain ⟨C,hC,est⟩ := weighted_complete
  refine ⟨C,hC,?_⟩
  intro H X
  let P := H.factorial*H.factorial
  have hp : 0<P := Nat.mul_pos H.factorial_pos H.factorial_pos
  have fac (d) (hd : d∈Icc 2 H) : d∣H.factorial :=
    Nat.dvd_factorial (by have := (mem_Icc.mp hd).1; omega) (mem_Icc.mp hd).2
  have moment := est H H P hp (fun d hd => (fac d hd).trans (Nat.dvd_mul_right ..))
  let M (d : ℕ) := (harmonic (H/d):ℝ)/d
  have hb (d n : ℕ) : |mass d H n|≤M d := by
    rw [mass,abs_mul,abs_of_nonneg (by positivity : 0≤1/(d:ℝ))]
    have r := ThetaHardyMassVariance.row_abs d (H/d) n
    simpa [M,div_eq_inv_mul] using mul_le_mul_of_nonneg_left r (by positivity : 0≤1/(d:ℝ))
  have endpoint := ThetaHardyPeriodEndpoint.square (Icc 2 H) id (fun d => mass d H) M hp
    (fun d hd => by have := (mem_Icc.mp hd).1; change 0<d; omega)
    (fun d hd e he => Nat.mul_dvd_mul (fac d hd) (fac e he))
    (fun d _ n => congrArg (fun x : ℝ => (1/d)*x) (row_onMod d (H/d) n)) (fun d _ => hb d) X
  change (∑ n∈range X,(weighted H H n)^2)≤(X:ℝ)*mean P (fun n => (weighted H H n)^2)+
    2*(∑ d∈Icc 2 H,(d:ℝ)*M d)^2 at endpoint
  have size : (∑ d∈Icc 2 H,(d:ℝ)*M d)≤(H:ℝ)*majorant := by
    have row (d) (hd : d∈Icc 2 H) : (d:ℝ)*M d=(harmonic (H/d):ℝ) := by
      have pos : 0<d := by have := (mem_Icc.mp hd).1; omega
      dsimp [M];field_simp
    rw [sum_congr rfl row]
    exact cost H
  have mp (d : ℕ) : 0≤M d := div_nonneg (by simpa [harmonic] using ThetaReciprocalBlocks.harmonic_mono_real (Nat.zero_le (H/d))) (Nat.cast_nonneg d)
  apply endpoint.trans
  rw [mul_comm C]
  gcongr <;> first | positivity | exact sum_nonneg (fun d _ => mul_nonneg (Nat.cast_nonneg _) (mp d))


theorem bound : ∃ C : ℝ,0≤C ∧ ∀ H X : ℕ,(∑ n∈range X,(weighted H H n)^2)≤C*((X:ℝ)+H^2) := by
  obtain ⟨C,pos,h⟩ := finite
  refine ⟨C+2*majorant^2,by positivity,?_⟩
  intro H X
  apply (h H X).trans
  nlinarith only [mul_nonneg pos (sq_nonneg (H:ℝ)),mul_nonneg (sq_nonneg majorant) (Nat.cast_nonneg X)]

end Arxiv.«2501.03234».ThetaHardySignedTailMoment
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailMoment.bound
