import ThetaHardySignedTailMoment

/-! A hyperbola with its low denominators removed has a power-saving complete second moment. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyUniformCutoffMoment
open ThetaHardyLabelAbel ThetaHardyLabelMoment ThetaPeriodMeans ThetaRowCorrelations ThetaHardyHarmonicEndpoint

def keep (N d : ℕ) : ℝ := if N<d then 1 else 0
def tail (N H n : ℕ) := low H (fun d => H/d) (keep N) n

lemma cutoff_weight {N : ℕ} (hN : 0<N) (d : ℕ) :
    |keep N d|≤(denominatorWeight N)⁻¹*denominatorWeight d := by
  have w : 0<denominatorWeight N := rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  rw [keep]
  split_ifs with h
  · rw [abs_one,←div_eq_inv_mul,one_le_div w]
    exact rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h.le) (by norm_num)
  · rw [abs_zero]
    exact mul_nonneg (inv_nonneg.mpr w.le) (rpow_nonneg (Nat.cast_nonneg d) _)

theorem endpoint (N H X : ℕ) {P : ℕ} (hp : 0<P)
    (fac : ∀ d∈Icc 2 H,∀ e∈Icc 2 H,d*e∣P) :
    (∑ n∈range X,(tail N H n)^2)≤(X:ℝ)*mean P (fun n => (tail N H n)^2)+2*((H:ℝ)*majorant)^2 := by
  let M (d : ℕ) := (harmonic (H/d):ℝ)/d
  let f (d n : ℕ) := (keep N d/d)*row d (H/d) n
  have mp (d : ℕ) : 0≤M d := div_nonneg (by simpa [harmonic] using ThetaReciprocalBlocks.harmonic_mono_real (Nat.zero_le (H/d))) (Nat.cast_nonneg d)
  have hb (d n : ℕ) : |f d n|≤M d := by
    let z := ThetaHardyMassVariance.row_abs d (H/d) n
    dsimp [f,keep]
    split_ifs
    · rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/(d:ℝ))]
      simpa [M,div_eq_inv_mul] using mul_le_mul_of_nonneg_left z (by positivity : 0≤1/(d:ℝ))
    · simpa only [zero_div,zero_mul,abs_zero] using mp d
  have E := ThetaHardyPeriodEndpoint.square (Icc 2 H) id f M hp
    (fun d hd => by have := (mem_Icc.mp hd).1;change 0<d;omega) fac
    (fun d _ n => congrArg (fun x : ℝ => (keep N d/d)*x) (row_onMod d (H/d) n)) (fun d _ => hb d) X
  have bound : (∑ d∈Icc 2 H,(d:ℝ)*M d)≤(H:ℝ)*majorant := by
    have cell (d) (hd : d∈Icc 2 H) : (d:ℝ)*M d=(harmonic (H/d):ℝ) := by
      have p : 0<d := by have := (mem_Icc.mp hd).1;omega
      dsimp [M];field_simp
    rw [sum_congr rfl cell]
    exact cost H
  apply E.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (mp d)) bound 2) (by norm_num)

theorem original : ∃ C : ℝ,0≤C ∧ ∀ N H X : ℕ,0<N →
    (∑ n∈range X,(tail N H n)^2)≤(X:ℝ)*(denominatorWeight N)⁻¹^2*C+2*((H:ℝ)*majorant)^2 := by
  obtain ⟨C,c,est⟩ := weighted_low_complete
  refine ⟨C,c,?_⟩
  intro N H X hN
  let P := H.factorial*H.factorial
  have hp : 0<P := Nat.mul_pos H.factorial_pos H.factorial_pos
  have fac (d) (m : d∈Icc 2 H) : d∣H.factorial :=
    Nat.dvd_factorial (by have := (mem_Icc.mp m).1;omega) (mem_Icc.mp m).2
  have mom := est H 1 P (by decide) hp (fun d m => (fac d m).trans (Nat.dvd_mul_right ..))
    (by simpa [moduli_one]) (fun d => H/d) (keep N) (denominatorWeight N)⁻¹
    (inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg N) _)) (fun d _ => cutoff_weight hN d)
  simp only [sieve_one,one_mul,ThetaPrimeSieve.normalizer,moduli_one,sum_singleton,Nat.totient_one,Nat.cast_one,inv_one] at mom
  apply (endpoint N H X hp (fun d hd e he => Nat.mul_dvd_mul (fac d hd) (fac e he))).trans
  rw [mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left mom (Nat.cast_nonneg X)) _

end Arxiv.«2501.03234».ThetaHardyUniformCutoffMoment
#print axioms Arxiv.«2501.03234».ThetaHardyUniformCutoffMoment.original
