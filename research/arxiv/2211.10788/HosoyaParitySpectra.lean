import HosoyaFrequencyAlgebra

/-! Sampling an exponential polynomial after a positive index on either parity
removes the zero frequency and turns all remaining real frequencies positive. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def paritySpectrum (k : ℕ) (F : FrequencyAlgebra K) : FrequencyAlgebra K :=
  F.coeff.sum fun a p =>
    MonoidAlgebra.single (a^2) (C (a^k)*p.comp (C (k:K)+C 2*X))

theorem parity_moment (F : FrequencyAlgebra K) (k n : ℕ) :
    momentHom n (paritySpectrum k F) = momentHom (k+2*n) F := by
  classical
  rw [momentHom_eq F]
  simp only [paritySpectrum,Finsupp.sum,map_sum,momentHom,MonoidAlgebra.liftNCRingHom_single,
    coe_evalRingHom,powMonoidHom_apply,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    Polynomial.eval_add,Polynomial.eval_X,polyMoment,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro a _
  push_cast
  rw [pow_add,pow_mul]
  ring

theorem positive_parity_spectrum (ι : K →+* ℝ) (F : FrequencyAlgebra K) {k : ℕ}
    (hk : 0<k) : ∀ x ∈ (paritySpectrum k F).coeff.support, 0<ι x := by
  classical
  intro x hx
  by_contra! bad
  apply Finsupp.mem_support_iff.mp hx
  simp only [paritySpectrum,Finsupp.sum,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases eq : a^2=x
  · have az : a=0 := by
      by_contra nz
      have : 0<ι (a^2) := by rw [map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero ι).mpr nz)
      exact (not_lt.mpr bad) (eq ▸ this)
    simp [az,zero_pow hk.ne']
  · simp [eq]

#print axioms parity_moment
#print axioms positive_parity_spectrum
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
