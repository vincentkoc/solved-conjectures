import HosoyaBinomialSpectralStride
import HosoyaSplitParityClassification
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Descent from arbitrary rational recurrences to Golden spectra on each sampled progression. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Filter HosoyaRadicalClasses
noncomputable section

private theorem complex_spectral (E : LinearRecurrence ℚ) (f : ℕ→ℤ)
    (sol : E.IsSolution (fun n => (f n:ℚ))) : EventuallySpectral (fun n => (f n:ℂ)) := by
  let R : LinearRecurrence ℂ := ⟨E.order,fun i => (algebraMap ℚ ℂ (E.coeffs i))⟩
  apply eventually_spectral_of_split R _ (IsAlgClosed.splits _)
  intro n
  change (f (n+E.order):ℂ)=∑ i : Fin E.order,(algebraMap ℚ ℂ (E.coeffs i))*(f (n+i):ℂ)
  simpa only [map_sum,map_mul,map_intCast] using congrArg (algebraMap ℚ ℂ) (sol n)

theorem descended_hosoya_stride {f g : ℕ→ℤ} (E R : LinearRecurrence ℚ)
    (hf : E.IsSolution (fun n => (f n:ℚ))) (hg : R.IsSolution (fun n => (g n:ℚ)))
    {r d : ℕ} (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    ∃ N L : ℕ, 0<L ∧ ∀ a : ℕ, 0<a → N≤a →
      (∃ F : FrequencyAlgebra Golden, ∀ n, momentHom n F=(f (a+L*n):Golden)) ∧
      (∃ G : FrequencyAlgebra Golden, ∀ n, momentHom n G=(g (a+L*n):Golden)) := by
  obtain ⟨F,fs⟩ := complex_spectral E f hf
  obtain ⟨G,gs⟩ := complex_spectral R g hg
  obtain ⟨a,fa⟩ := eventually_atTop.1 fs
  obtain ⟨b,gb⟩ := eventually_atTop.1 gs
  let ι := Complex.ofRealHom.comp realPlace.toRingHom
  let N := a+b
  have fv (n : ℕ) (hn : N≤n) : momentHom n F=ι (f n:Golden) := by
    rw [map_intCast]; exact (fa n (by dsimp [N] at hn;omega)).symm
  have gv (n : ℕ) (hn : N≤n) : momentHom n G=ι (g n:Golden) := by
    rw [map_intCast]; exact (gb n (by dsimp [N] at hn;omega)).symm
  have nn (n : ℕ) : plusAmp r*(phi^d)^n+minusAmp r*(conjugate^d)^n≠0 := by
    rw [←binet_progression]
    apply Nat.cast_ne_zero.mpr
    have fib := Nat.fib_pos.mpr (by omega : 0<r+d*n+2)
    unfold lucasFibonacciSum
    omega
  have value (n : ℕ) : (f n:Golden)*(g n:Golden)=plusAmp r*(phi^d)^n+minusAmp r*(conjugate^d)^n := by
    rw [←binet_progression];exact_mod_cast prod n
  have first : phi≠0 := by simpa only [pow_one] using (distinct_progression r 1 (by decide)).1
  obtain ⟨L,lp,supply⟩ := binomial_spectral_stride ι F G (fun n => (f n:Golden)) (fun n => (g n:Golden))
    fv gv (pow_ne_zero _ first) (other_progression_nonzero r d).1 nn value
  exact ⟨N,L,lp,supply⟩

#print axioms descended_hosoya_stride
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
