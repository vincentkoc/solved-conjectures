import CunninghamJonesParameterCompletion

/-! A scaled local parameter has full radical degree in the Laurent field. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem uniformizer_radical_irreducible {c : K} (hc : c ≠ 0) {d : ℕ} (hd : 0 < d) :
    Irreducible ((X : (seriesField K)[X])^d -
      C (algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C c * PowerSeries.X))) := by
  let u : PowerSeries K := PowerSeries.C c * PowerSeries.X
  let f : (PowerSeries K)[X] := X^d-C u
  have hm : f.Monic := monic_X_pow_sub_C _ hd.ne'
  have hprime := Ideal.isPrime_span_singleton_of_prime (PowerSeries.X_prime (R:=K))
  have h0 : f.coeff 0 = -u := by simp [f,coeff_X_pow,hd.ne]
  have hE : Irreducible f := by
    refine irreducible_of_eisenstein_criterion hprime ?_ ?_ ?_ ?_ hm.isPrimitive
    · rw [hm.leadingCoeff,Ideal.mem_span_singleton]
      exact PowerSeries.X_prime.not_dvd_one
    · intro n hn
      rw [show f.degree = d from degree_X_pow_sub_C hd _] at hn
      have lt : n < d := WithBot.coe_lt_coe.mp hn
      by_cases z : n=0
      · subst n
        rw [h0,Ideal.neg_mem_iff,Ideal.mem_span_singleton]
        exact dvd_mul_left _ _
      · simp [f,coeff_X_pow,coeff_C,z,lt.ne]
    · rw [show f.degree = d from degree_X_pow_sub_C hd _]
      exact Nat.cast_pos.mpr hd
    · rw [h0,Ideal.neg_mem_iff,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
        PowerSeries.X_pow_dvd_iff]
      intro h
      exact hc (by simpa [u] using h 1 (by decide))
  simpa [f,u] using (hm.irreducible_iff_irreducible_map_fraction_map (K:=seriesField K)).mp hE

#print axioms uniformizer_radical_irreducible
end
end CunninghamChain.JonesMonodromy
