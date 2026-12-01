import GoodmanContractiveExtrapolation
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! A factored rational denominator acts on the original Taylor coefficients by shifts. -/
open Filter
open scoped Topology
namespace GoodmanConjecture.RationalCoefficients

theorem mul_variable {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (fun z => z*f z) (n+1)=coeff f n := by
  have h : iteratedDeriv (n+1) (fun z => z*f z) 0 =
      (n+1 : ℕ)*iteratedDeriv n f 0 := by
    rw [iteratedDeriv_fun_mul (by fun_prop) hf.contDiffAt]
    rw [Finset.sum_eq_single 1]
    · simp [iteratedDeriv_fun_id_zero]
    · intro i hi ne
      simp [iteratedDeriv_fun_id_zero,ne]
    · simp
  unfold coeff
  rw [h,Nat.factorial_succ]
  push_cast
  field_simp

theorem mul_factor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (u : ℂ) (n : ℕ) :
    coeff (fun z => (1-u*z)*f z) (n+1) = coeff f (n+1)-u*coeff f n := by
  have eq : (fun z => (1-u*z)*f z) = fun z => f z-u*(z*f z) := by
    funext z
    ring
  have hg : AnalyticAt ℂ (fun z => u*(z*f z)) 0 := by fun_prop
  rw [eq,← mul_variable hf n]
  unfold coeff
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, iteratedDeriv_const_mul_field]
  ring

private theorem polynomial_iterate (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n P.eval = (Polynomial.derivative^[n] P).eval := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext (fun z => Polynomial.deriv _)

theorem polynomial_tail (P : Polynomial ℂ) (n : ℕ) (hn : P.natDegree < n) :
    coeff P.eval n=0 := by
  simp [coeff,polynomial_iterate,Polynomial.iterate_derivative_eq_zero hn]

/-- The product of the normalized linear denominator factors with reciprocal poles in `us`. -/
noncomputable def denominator (us : List ℂ) (z : ℂ) : ℂ :=
  (us.map (fun u => 1-u*z)).prod

theorem contractive_of_factors {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (us : List ℂ)
    (hu : ∀ u ∈ us, ‖u‖ ≤ 1) (P : Polynomial ℂ) (start : ℕ)
    (deg : P.natDegree < start+us.length)
    (germ : (fun z => denominator us z*f z) =ᶠ[𝓝 0] P.eval) :
    Contractive us.length (fun n => coeff f (n+start)) := by
  induction us generalizing f start with
  | nil =>
    intro n
    have h : f =ᶠ[𝓝 0] P.eval := by simpa [denominator] using germ
    change coeff f (n+start)=0
    calc
      coeff f (n+start) = coeff P.eval (n+start) := by
        unfold coeff
        rw [Filter.EventuallyEq.iteratedDeriv_eq (n+start) h]
      _ = 0 := polynomial_tail P (n+start) (by simp at deg; omega)
  | cons u us ih =>
    refine ⟨u,hu u (by simp),?_⟩
    let g := fun z => (1-u*z)*f z
    have hg : AnalyticAt ℂ g 0 := by dsimp [g]; fun_prop
    have next : (fun z => denominator us z*g z) =ᶠ[𝓝 0] P.eval := by
      simpa [denominator,g,mul_assoc,mul_comm,mul_left_comm] using germ
    have tailBound := ih hg (fun v hv => hu v (by simp [hv])) (start+1) (by simp at deg; omega) next
    convert tailBound using 2 with n
    change coeff f (n+1+start)-u*coeff f (n+start)=coeff g (n+(start+1))
    rw [show n+(start+1)=(n+start)+1 by omega, mul_factor hf u]
    rw [show n+1+start=(n+start)+1 by omega]

#print axioms GoodmanConjecture.RationalCoefficients.mul_factor
#print axioms GoodmanConjecture.RationalCoefficients.polynomial_tail
#print axioms GoodmanConjecture.RationalCoefficients.contractive_of_factors
end GoodmanConjecture.RationalCoefficients
