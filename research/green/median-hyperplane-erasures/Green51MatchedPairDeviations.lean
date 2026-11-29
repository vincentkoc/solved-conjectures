import Green51PartitionMomentTilts

/-! # An additive two-sided deviation estimate for disjoint sampled pairs -/

open scoped Pointwise

open Finset Real Green35SidonRounding
open scoped Classical
namespace Green51PartitionConcentration

variable {V I : Type*} [DecidableEq V]

noncomputable def match_bad (A : Finset V) (p : V → ℝ) (E : Finset I) (edge : I → Finset V)
    (m u : ℝ) : ℝ := expect A p (fun S => if u≤|(groupCount E edge S:ℝ)-m| then 1 else 0)

theorem matching_deviation (A : Finset V) (p : V → ℝ) (hp : ∀ x∈A,p x∈Set.Icc 0 1)
    (E : Finset I) (edge : I → Finset V) (inside : ∀ e∈E,edge e ⊆ A)
    (dis : (E:Set I).PairwiseDisjoint edge) (v u : ℝ) (pos : 0 ≤ v) (small : v ≤ 1/2) :
    let m := ∑ e∈E,∏ x∈edge e,p x
    match_bad A p E edge m u ≤ 2*exp (2*v^2*m-v*u) := by
  intro m
  have mp : 0 ≤ m := sum_nonneg (fun e he => prod_nonneg (fun x hx => (hp x (inside e he hx)).1))
  let hi := fun S => exp (v*(groupCount E edge S:ℝ)+(-v*m-v*u))
  let lo := fun S => exp ((-v)*(groupCount E edge S:ℝ)+(v*m-v*u))
  have fence : match_bad A p E edge m u ≤ expect A p (fun S => hi S+lo S) := by
    apply expect_mono hp
    intro S _
    by_cases yes : u≤|(groupCount E edge S:ℝ)-m|
    · simp only [if_pos yes]
      rcases le_abs.mp yes with h|h
      · have grow := mul_le_mul_of_nonneg_left h pos
        have nonneg : 0 ≤ v*(groupCount E edge S:ℝ)+(-v*m-v*u) := by linarith
        exact (one_le_exp_iff.mpr nonneg).trans (le_add_of_nonneg_right (exp_pos _).le)
      · have grow := mul_le_mul_of_nonneg_left h pos
        have nonneg : 0 ≤ (-v)*(groupCount E edge S:ℝ)+(v*m-v*u) := by linarith
        exact (one_le_exp_iff.mpr nonneg).trans (le_add_of_nonneg_left (exp_pos _).le)
    · simp only [if_neg yes]
      exact add_nonneg (exp_pos _).le (exp_pos _).le
  obtain ⟨e1,e2⟩ := two_sided_tilt pos small
  have upper : expect A p hi ≤ exp (2*v^2*m-v*u) := by
    apply (matching_mgf A p hp E edge inside dis v (-v*m-v*u)).trans
    apply exp_le_exp.mpr
    change (exp v-1)*m+(-v*m-v*u) ≤ _
    linarith only [mul_le_mul_of_nonneg_right e1 mp]
  have lower : expect A p lo ≤ exp (2*v^2*m-v*u) := by
    apply (matching_mgf A p hp E edge inside dis (-v) (v*m-v*u)).trans
    apply exp_le_exp.mpr
    change (exp (-v)-1)*m+(v*m-v*u) ≤ _
    linarith only [mul_le_mul_of_nonneg_right e2 mp]
  rw [expect_add] at fence
  linarith only [fence,upper,lower]

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.match_bad
#print axioms Green51PartitionConcentration.matching_deviation
