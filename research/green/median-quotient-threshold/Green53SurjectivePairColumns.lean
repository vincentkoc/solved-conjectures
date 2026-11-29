import Green53RelativeRateConvexity

/-! # Normalization of the second moment at fixed excess dimension -/

open scoped Pointwise

namespace Green53MedianQuotientThreshold

theorem term_normalization (M h p q c : ℝ) (hm : M≠0) (hp : p≠0) (hc : c≠0) (K l d : ℕ) :
    (M^l*(h^l*(q^(l+d))^K))/(M^l*(c*p^(l+d))^K)^2=
      ((q^d)^K/((c*p^d)^K)^2)*((h/M)*(q/(p^2))^K)^l := by
  simp only [pow_add,mul_pow,div_pow]
  field_simp
  ring

theorem normalized_column (M h : ℝ) (hm : M≠0) (one : M-1≠0) (hp : h≠0) :
    (1-1/M-1/M+1/(M*h))/((M-1)/M)^2=1+(M/h-1)/(M-1)^2 := by
  field_simp
  ring

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.term_normalization
#print axioms Green53MedianQuotientThreshold.normalized_column
