import Green33PolynomialPhaseWindows

/-! Small perturbations of a polynomial square on its square-root scale. -/
namespace Green33PolynomialBudgets
open Finset Filter Polynomial
open scoped Classical Topology

/-- A vanishing relative perturbation and the window deficit share the
same linear threshold on every later polynomial value. -/
theorem combined_cutoff (P:ℕ[X]) (degree:0<P.natDegree) (D:ℕ→ℕ)
    (small:Tendsto (fun n:ℕ=>(D n:ℝ)/((P.eval n:ℕ):ℝ)) atTop (𝓝 0)) (K:ℕ) (kp:0<K) :
    ∃ C:ℕ,0<C ∧ ∀ H b:ℕ,C*(H+1)≤b^P.natDegree → ∀ n≥b,K*(H+D n+1)≤P.eval n := by
  have tiny:=small.eventually_lt_const (show 0<1/(2*(K:ℝ)) by positivity)
  obtain ⟨N,tail⟩:=eventually_atTop.mp tiny
  let C:=2*K+(N+1)^P.natDegree+1
  refine ⟨C,by dsimp [C];omega,fun H b high n nb=>?_⟩
  have big:C≤b^P.natDegree:=(Nat.le_mul_of_pos_right C (Nat.succ_pos H)).trans high
  have bn:N<b:=by
    by_contra! no
    have up:=Nat.pow_le_pow_left (show b≤N+1 by omega) P.natDegree
    dsimp [C] at big;omega
  have posn:0<n:=by omega
  have lower:=power_le_eval P (by intro h;simp [h] at degree) n
  have vp:0<((P.eval n:ℕ):ℝ):=by exact_mod_cast (lt_of_lt_of_le (pow_pos posn _) lower)
  have raw:=(div_lt_div_iff₀ vp (show 0<2*(K:ℝ) by positivity)).mp (tail n (by omega))
  have dcap:2*K*D n≤P.eval n:=by exact_mod_cast (show 2*(K:ℝ)*(D n:ℝ)≤((P.eval n:ℕ):ℝ) by nlinarith only [raw])
  have kh:2*K*(H+1)≤P.eval n:=
    (Nat.mul_le_mul_right (H+1) (show 2*K≤C by dsimp [C];omega)).trans
      (high.trans ((Nat.pow_le_pow_left nb _).trans lower))
  nlinarith only [dcap,kh]

#print axioms combined_cutoff
end Green33PolynomialBudgets
