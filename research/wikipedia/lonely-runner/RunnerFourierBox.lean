import RunnerAntipodeCoordinates
import Mathlib.Analysis.Fourier.AddCircle

/-! Independence of bounded Fourier frequencies in the absence of a short integer relation. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset MeasureTheory

local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

theorem mean_char (b : ℤ) :
    (∫ t : Circle, fourier b t ∂AddCircle.haarAddCircle)=if b=0 then 1 else 0 := by
  split_ifs with h
  · subst b
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ:=AddCircle.haarAddCircle)
      (fourier_add_half_inv_index h (by norm_num : 0<(1:ℝ)))

theorem char_sum {ι : Type*} (A : Finset ι) (b : ι → ℤ) (t : Circle) :
    fourier (∑ i∈A,b i) t=∏ i∈A,fourier (b i) t := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i a hi ih => rw [sum_insert hi,prod_insert hi,fourier_add,ih]

theorem uncorrelated_mean {k : ℕ} (v : Fin k → ℤ) (F : Fin k → Finset ℤ)
    (hz : ∀ i,0∈F i)
    (hfree : ∀ a ∈ Fintype.piFinset F, (∑ i,a i*v i)=0 → a=0)
    (c : Fin k → ℤ → ℂ) :
    (∫ t : Circle, ∏ i, ∑ j∈F i,c i j * fourier (j*v i) t ∂AddCircle.haarAddCircle)=
      ∏ i,c i 0 := by
  classical
  let S := Fintype.piFinset F
  let w (a : Fin k → ℤ) := ∏ i,c i (a i)
  let freq (a : Fin k → ℤ) := ∑ i,a i*v i
  have expand (t : Circle) : (∏ i, ∑ j∈F i,c i j * fourier (j*v i) t)=
      ∑ a∈S,w a * fourier (freq a) t := by
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [prod_mul_distrib]
    exact congrArg (w a * ·) (char_sum univ _ t).symm
  simp_rw [expand]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,mean_char]
    rw [sum_eq_single (0:Fin k → ℤ)]
    · simp [w,freq]
    · intro b hb hn
      rw [if_neg (fun h => hn (hfree b hb h)),mul_zero]
    · exact fun h => False.elim (h (Fintype.mem_piFinset.mpr hz))
  · intro a _
    exact (continuous_const.mul (fourier (freq a)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem group_frequencies {ι : Type*} (J : Finset ι) (B : Finset ℤ) (f : ι → ℤ)
    (hf : ∀ j∈J,f j∈B) (a : ι → ℂ) (v : ℤ) (t : Circle) :
    (∑ j∈J,a j*fourier (f j*v) t)=
      ∑ b∈B,(∑ j∈J with f j=b,a j)*fourier (b*v) t := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun j => a j*fourier (f j*v) t)]
  apply Finset.sum_congr rfl
  intro b _
  rw [sum_mul]
  exact Finset.sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem labelled_mean {k : ℕ} {ι : Type*} (v : Fin k → ℤ) (B : Finset ℤ) (h0 : 0∈B)
    (hfree : ∀ a : Fin k → ℤ, (∀ i,a i∈B) → (∑ i,a i*v i)=0 → a=0)
    (J : Fin k → Finset ι) (f : Fin k → ι → ℤ) (hf : ∀ i j, j∈J i → f i j∈B)
    (c : Fin k → ι → ℂ) :
    (∫ t : Circle, ∏ i, ∑ j∈J i,c i j*fourier (f i j*v i) t ∂AddCircle.haarAddCircle)=
      ∏ i, ∑ j∈J i with f i j=0,c i j := by
  classical
  simp_rw [fun i t => group_frequencies (J i) B (f i) (hf i) (c i) (v i) t]
  exact uncorrelated_mean v (fun _ => B) (fun _ => h0)
    (fun a ha => hfree a (Fintype.mem_piFinset.mp ha)) _

#print axioms LonelyRunnerConjecture.HalfScale.uncorrelated_mean

end LonelyRunnerConjecture.HalfScale
