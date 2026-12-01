import Erdos66AbelSquareIdentity
import Erdos66GeometricErrorBudget

/-! Control of the squared generating series is uniform in its argument.
Only the modulus enters the finite error bound. -/

open AdditiveCombinatorics Complex Real Erdos66AbelSquareIdentity Erdos66GeometricErrorBudget

namespace Erdos66AbelConvolutionApproximation

theorem finite (A : Set ℕ) {N : ℕ} (Npos : 0<N) {ε E c : ℝ} (ep : 0≤ε)
    (h : ∀ n : ℕ, |(sumRep A n:ℝ)-c*Real.log n| ≤ E+ε*Real.log n)
    {z : ℂ} (hz : ‖z‖<1) :
    ‖series A z^2-(c*Real.log N:ℝ)/(1-z)‖ ≤
    (E+ε*Real.log N)/(1-‖z‖)+(|c|+ε)*(5*N+‖z‖/(1-‖z‖)^2/N) := by
  obtain ⟨sm,bound⟩ := weighted_error ep h Npos (norm_nonneg z) hz
  let C : ℝ := c*Real.log N
  let f := fun n : ℕ => (((sumRep A n:ℝ)-C:ℝ):ℂ)*z^n
  have each (n : ℕ) : ‖f n‖=|(sumRep A n:ℝ)-C| * ‖z‖^n := by
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  have fn : Summable (fun n => ‖f n‖) := sm.congr (fun n => (each n).symm)
  have q := (hasSum_geometric_of_norm_lt_one hz).mul_left (C:ℂ)
  have eqn : series A z^2-(C:ℂ)/(1-z)=∑' n,f n := by
    rw [square A hz,div_eq_mul_inv,←q.tsum_eq,←(rep_summable A hz).tsum_sub q.summable]
    apply tsum_congr
    intro n
    simp only [f,Complex.ofReal_sub,Complex.ofReal_natCast,sub_mul]
  rw [show c*Real.log N=C by rfl,eqn]
  exact (norm_tsum_le_tsum_norm fn).trans ((tsum_congr each).le.trans bound)

end Erdos66AbelConvolutionApproximation
