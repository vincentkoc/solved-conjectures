import HosoyaSplitRecurrences
import HosoyaConstantSpectrum
import HosoyaParitySpectra
import HosoyaGoldenUnitExponents

/-! A factor is eventually constant on each parity for split recurrences of arbitrary orders. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Filter HosoyaRadicalClasses
noncomputable section

/-- The factor which becomes constant may depend on the parity. -/
theorem split_factor_parities {f g : ℕ→ℤ} {r d : ℕ} (hd : 0<d)
    (hf : EventuallySpectral (fun n => (f n:Golden)))
    (hg : EventuallySpectral (fun n => (g n:Golden)))
    (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    ∃ N : ℕ, ∀ j : Fin 2,
      (∀ n : ℕ, f (2*(N+n)+j)=f (2*N+j)) ∨ (∀ n : ℕ, g (2*(N+n)+j)=g (2*N+j)) := by
  obtain ⟨F,fb⟩ := hf
  obtain ⟨G,gb⟩ := hg
  obtain ⟨A,fa⟩ := eventually_atTop.1 fb
  obtain ⟨B,ga⟩ := eventually_atTop.1 gb
  let N := A+B+1
  refine ⟨N,?_⟩
  intro j
  let k : ℕ := 2*N+j
  have hk : 0<k := by dsimp [k,N]; omega
  have fa' (n : ℕ) : momentHom n (paritySpectrum k F)=(f (k+2*n):Golden) := by
    rw [parity_moment]; exact (fa _ (by dsimp [k,N]; omega)).symm
  have ga' (n : ℕ) : momentHom n (paritySpectrum k G)=(g (k+2*n):Golden) := by
    rw [parity_moment]; exact (ga _ (by dsimp [k,N]; omega)).symm
  have hp (n : ℕ) : f (k+2*n)*g (k+2*n)=(lucasFibonacciSum ((r+d*k)+(2*d)*n):ℤ) := by
    rw [prod,show r+d*(k+2*n)=r+d*k+2*d*n by ring]
  have result := positive_hosoya_factor realPlace.toRingHom (r+d*k) d hd _ _
    (fun n => f (k+2*n)) (fun n => g (k+2*n)) (positive_parity_spectrum _ F hk)
    (positive_parity_spectrum _ G hk) fa' ga' hp
  simpa only [k,mul_add,add_right_comm (2*N) (j:ℕ),add_zero,mul_zero] using result

def extendRecurrence (E : LinearRecurrence ℚ) : LinearRecurrence Golden :=
  ⟨E.order,fun i => algebraMap ℚ Golden (E.coeffs i)⟩

private theorem extend_charPoly (E : LinearRecurrence ℚ) :
    (extendRecurrence E).charPoly=E.charPoly.map (algebraMap ℚ Golden) := by
  simp [extendRecurrence,LinearRecurrence.charPoly,Polynomial.map_sub,Polynomial.map_monomial,
    Polynomial.map_sum]
  rfl

private theorem extend_solution (E : LinearRecurrence ℚ) (f : ℕ → ℤ)
    (h : E.IsSolution (fun n => (f n:ℚ))) :
    (extendRecurrence E).IsSolution (fun n => (f n:Golden)) := by
  intro n
  change (f (n+E.order):Golden)=∑ i : Fin E.order, algebraMap ℚ Golden (E.coeffs i)*(f (n+i):Golden)
  simpa only [map_sum,map_mul,map_intCast] using congrArg (algebraMap ℚ Golden) (h n)

/-- Each parity has a constant tail factor on every positive-stride upper progression.
The two rational linear recurrences may have arbitrary order, with zero and repeated roots. -/
theorem arbitrary_order_split_factor_classification {f g : ℕ→ℤ}
    (E T : LinearRecurrence ℚ) (hf : E.IsSolution (fun n => (f n:ℚ)))
    (hg : T.IsSolution (fun n => (g n:ℚ)))
    (sf : (E.charPoly.map (algebraMap ℚ Golden)).Splits)
    (sg : (T.charPoly.map (algebraMap ℚ Golden)).Splits)
    {r d : ℕ} (hd : 0<d) (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    ∃ N : ℕ, ∀ j : Fin 2,
      (∀ n : ℕ, f (2*(N+n)+j)=f (2*N+j)) ∨ (∀ n : ℕ, g (2*(N+n)+j)=g (2*N+j)) := by
  apply split_factor_parities hd _ _ prod
  · apply eventually_spectral_of_split (extendRecurrence E) (extend_solution E f hf)
    rwa [extend_charPoly]
  · apply eventually_spectral_of_split (extendRecurrence T) (extend_solution T g hg)
    rwa [extend_charPoly]

#print axioms arbitrary_order_split_factor_classification
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
