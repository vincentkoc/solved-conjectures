import HosoyaCoindexLogMassCount

/-! Normalization preserves the square-root error with a single logarithm. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Real
noncomputable section

theorem divide_effective_mass {x n m s ψ : ℝ} (np : 0<n) (hl : 1≤log x)
    (count : m*log x≤sqrt x*log x+2*s) (weight : n*s≤ψ)
    (psi : ψ≤x+sqrt x*(21*n*log x^2)) :
    m≤2*x/(n*log x)+43*sqrt x*log x := by
  have lp : 0<log x := by linarith
  have first := mul_le_mul_of_nonneg_left count np.le
  have base : n*(sqrt x*log x)≤n*(sqrt x*log x^2) := by
    apply mul_le_mul_of_nonneg_left _ np.le
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    nlinarith only [hl,sq_nonneg (log x-1)]
  have eq : 2*x/(n*log x)+43*sqrt x*log x=
      (2*x+43*sqrt x*log x*(n*log x))/(n*log x) := by field_simp
  rw [eq,le_div_iff₀ (mul_pos np lp)]
  nlinarith only [first,weight,psi,base]

#print axioms divide_effective_mass
end
end Arxiv.«2211.10788».CoindexDiscriminants
