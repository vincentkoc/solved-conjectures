import Green84UnitCharacters
import Green84SignedLagSections

/-! Fourier extraction for a pair of real-coefficient polynomials. -/

open Finset Complex MeasureTheory Green84UnitCharacters Green84SignedLagSections
open scoped ComplexConjugate

namespace Green84PairedSpectrum

noncomputable def poly (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ i ∈ s,(a i:ℂ)*wave i x

theorem continuous_poly (s : Finset ℕ) (a : ℕ → ℝ) : Continuous (poly s a) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (wave_cont i))

theorem half (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : poly s a (x+1/2)=poly s (twist a) x := by
  unfold poly
  apply sum_congr rfl
  intro i _
  rw [wave_add_time,wave_half,twist]
  push_cast
  ring

theorem periodic (s : Finset ℕ) (a : ℕ → ℝ) : Function.Periodic (poly s a) 1 := by
  intro x
  unfold poly
  apply sum_congr rfl
  intro i _
  rw [wave_add_time]
  have h : wave i 1=1 := by simp [wave,Complex.exp_nat_mul_two_pi_mul_I]
  rw [h,mul_one]

theorem extract (s : Finset ℕ) (a b : ℕ → ℝ) (d : ℕ) :
    (∫ x in (0:ℝ)..1,wave (-(d:ℤ)) x*(poly s a x*conj (poly s b x)))=(lag s a b d:ℂ) := by
  let F (j i : ℕ) (x : ℝ) := ((a i:ℂ)*b j)*wave ((i:ℤ)-j-d) x
  have c (j i : ℕ) : Continuous (F j i) := continuous_const.mul (wave_cont _)
  have expan (x : ℝ) :
      wave (-(d:ℤ)) x*(poly s a x*conj (poly s b x))=∑ j ∈ s, ∑ i ∈ s,F j i x := by
    simp only [poly,map_sum,map_mul,Complex.conj_ofReal,wave_conj,mul_sum,sum_mul,F]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    calc _ = ((a i:ℂ)*b j)*(wave (i:ℤ) x*wave (-(j:ℤ)) x*wave (-(d:ℤ)) x) := by ring
         _ = _ := by simp only [wave_mul,sub_eq_add_neg]
  rw [show (fun x => wave (-(d:ℤ)) x*(poly s a x*conj (poly s b x)))=
    (fun x => ∑ j ∈ s, ∑ i ∈ s, F j i x) from funext expan,
    intervalIntegral.integral_finsetSum (fun j _ => (continuous_finsetSum _ (fun i _ => c j i)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun i _ => (c _ i).intervalIntegrable _ _)]
  unfold lag
  push_cast
  apply sum_congr rfl
  intro j _
  simp only [F,intervalIntegral.integral_const_mul,mean_wave,mul_ite,mul_one,mul_zero]
  have eq (i : ℕ) : (i:ℤ)-j-d=0 ↔ i=j+d := by omega
  simp only [eq]
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp_all

end Green84PairedSpectrum
