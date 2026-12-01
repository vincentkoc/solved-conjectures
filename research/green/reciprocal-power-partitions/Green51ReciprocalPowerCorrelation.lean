import Green51PowerMomentBudget
import Green51BooleanCubeDegree

/-! # Quantitative correlation of inverse powers with bounded-degree Boolean polynomials -/

open scoped Pointwise

open Filter Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators Topology

namespace Green51ReciprocalPowers

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def cost (j s : ℕ) : ℕ := j*((2^(s+1)-1)*(j+1)+2^(s+1))

def spectralCost (j s q : ℕ) : ℕ := j.gcd (q-1)*((2^(s+1)-1)*(j+1)+2^(s+1))

theorem spectral_le {j : ℕ} (pos : 0 < j) (s q : ℕ) : spectralCost j s q ≤ cost j s :=
  Nat.mul_le_mul_right _ (Nat.gcd_le_left _ pos)

theorem spectral_budget {j : ℕ} (pos : 0<j) (s : ℕ) {c : K} (nonzero : c≠0)
    (g : K → ℤ) (flat : ∀ h x,cubeProduct g (s+1) h x=1) :
    |((∑ x : K,additive (c*x⁻¹^j)*g x:ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤
      (spectralCost j s (Fintype.card K):ℝ)/((Fintype.card K:ℝ)-1) := by
  apply (phase_bound _ g s flat).trans
  unfold meanMass
  rw [cube_mass]
  have card : (1:ℝ)<(Fintype.card K:ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  have q : (0:ℝ)<(Fintype.card K:ℝ) := by positivity
  apply (div_le_div_iff₀ (pow_pos q _) (sub_pos.mpr card)).mpr
  have budget := (Int.cast_le (R := ℝ)).mpr (moment_budget_of_fibres (K := K) s (j.gcd (Fintype.card K-1)) c pos (gcd_fibres nonzero pos))
  push_cast at budget
  simp only [spectralCost,Nat.cast_mul]
  push_cast
  rw [pow_succ (Fintype.card K:ℝ) (s+1)]
  linarith only [budget]

theorem correlation_budget {j : ℕ} (pos : 0<j) (s : ℕ) {c : K} (nonzero : c≠0)
    (g : K → ℤ) (flat : ∀ h x,cubeProduct g (s+1) h x=1) :
    |((∑ x : K,additive (c*x⁻¹^j)*g x:ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤
      (cost j s:ℝ)/((Fintype.card K:ℝ)-1) := by
  apply (spectral_budget pos s nonzero g flat).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast spectral_le pos s (Fintype.card K))
    (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := K)))

theorem spectral_polynomial_budget {j : ℕ} (pos : 0<j) (s : ℕ) {c : K} (nonzero : c≠0)
    (P : K → F) (degree : Degree s P) :
    |((∑ x : K,additive (c*x⁻¹^j)*sign (P x):ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤
      (spectralCost j s (Fintype.card K):ℝ)/((Fintype.card K:ℝ)-1) :=
  spectral_budget pos s nonzero _ (boolean_flat s P degree)

theorem polynomial_budget {j : ℕ} (pos : 0<j) (s : ℕ) {c : K} (nonzero : c≠0)
    (P : K → F) (degree : Degree s P) :
    |((∑ x : K,additive (c*x⁻¹^j)*sign (P x):ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤
      (cost j s:ℝ)/((Fintype.card K:ℝ)-1) :=
  correlation_budget pos s nonzero _ (boolean_flat s P degree)

theorem uniform_cancellation {j : ℕ} (pos : 0<j) (s : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)]
    [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop) (c : ∀ n,K n) (nonzero : ∀ n,c n≠0)
    (P : ∀ n,K n → F) (degree : ∀ n,Degree s (P n)) :
    Tendsto (fun n => ((∑ x : K n,additive (c n*x⁻¹^j)*sign (P n x):ℤ):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 0) := by
  have q := (tendsto_natCast_atTop_atTop (R := ℝ)).comp grow
  have denom : Tendsto (fun n => (Fintype.card (K n):ℝ)-1) atTop atTop := by
    rw [tendsto_atTop] at q ⊢
    intro b
    filter_upwards [q (b+1)] with n hn
    change b+1 ≤ (Fintype.card (K n):ℝ) at hn
    linarith
  have small := (tendsto_const_nhds (x := (cost j s:ℝ))).div_atTop denom
  rw [Metric.tendsto_nhds]
  intro ε ep
  filter_upwards [small.eventually_lt_const (pow_pos ep (2^(s+1)))] with n hn
  rw [Real.dist_eq,sub_zero]
  by_contra! large
  exact (not_lt_of_ge ((pow_le_pow_left₀ ep.le large _).trans (polynomial_budget pos s (nonzero n) (P n) (degree n)))) hn

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.spectral_le
#print axioms Green51ReciprocalPowers.spectral_budget
#print axioms Green51ReciprocalPowers.correlation_budget
#print axioms Green51ReciprocalPowers.spectral_polynomial_budget
#print axioms Green51ReciprocalPowers.polynomial_budget
#print axioms Green51ReciprocalPowers.uniform_cancellation
