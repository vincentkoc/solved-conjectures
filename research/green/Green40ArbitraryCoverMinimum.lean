import Green40ArbitraryBlockPatch
import Green40BallVolumeGrowth

/-! # Exact finite recursion for the canonical arbitrary-set covering optimum -/

open Finset Green40 Green40RegularCoverHoles Green40ArbitraryBlockPatch Green40BallVolumeGrowth
open scoped Classical ENNReal Pointwise

namespace Green40ArbitraryCoverMinimum

private theorem feasible (R n : ℕ) :
    ∃ k, ∃ C : Finset (𝔽₂ n), IsCoveringFinset n R C ∧ C.card = k := by
  refine ⟨_,univ,covering_iff.mpr ?_,rfl⟩
  exact fun z => ⟨z,mem_univ _,by simp⟩

noncomputable def minimum (R n : ℕ) := Nat.find (feasible R n)

theorem attained (R n : ℕ) :
    ∃ C : Finset (𝔽₂ n), IsCoveringFinset n R C ∧ C.card = minimum R n :=
  Nat.find_spec (feasible R n)

theorem minimum_le {R n : ℕ} {C : Finset (𝔽₂ n)} (cov : IsCoveringFinset n R C) :
    minimum R n ≤ C.card := Nat.find_min' _ ⟨C,cov,rfl⟩

theorem density_at_minimum (R n : ℕ) : minDensityFinset n R =
    (minimum R n : ℝ≥0∞) * vol R n / (2:ℝ≥0∞)^n := by
  obtain ⟨C,cov,card⟩ := attained R n
  apply le_antisymm
  · rw [← card]
    exact iInf₂_le C cov
  · apply le_iInf₂
    intro A hA
    change (minimum R n : ℝ≥0∞)*vol R n/(2:ℝ≥0∞)^n ≤ (A.card : ℝ≥0∞)*vol R n/(2:ℝ≥0∞)^n
    gcongr
    exact_mod_cast minimum_le hA

theorem card_ball (R n : ℕ) : (hammingBallFinset n R).card = vol R n := by
  change _ = Nat.card (hammingBall n R)
  have e : ↥(hammingBallFinset n R) ≃ hammingBall n R :=
    Equiv.subtypeEquivRight fun _ => by simp [hammingBallFinset,hammingBall]
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma patch_budget {a b m v h c k z : ℕ} (cost : a ≤ c*z+h*b)
    (chosen : c ≤ k) (missing : h*m ≤ v) : a*m ≤ k*z*m+b*v := by
  calc
    a*m ≤ (c*z+h*b)*m := Nat.mul_le_mul_right _ cost
    _ = c*z*m+b*(h*m) := by ring
    _ ≤ k*z*m+b*v := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ chosen)) (Nat.mul_le_mul_left _ missing)

private theorem choose_centres (R s k : ℕ) :
    ∃ X : Finset (𝔽₂ s), X.card ≤ k ∧ (missed (centres R) X).card * (2^s)^k ≤
      2^s * (2^s-vol R s)^k := by
  have cube : Fintype.card (𝔽₂ s) = 2^s := by simp [ZMod.card]
  rw [← cube]
  apply exists_partial_cover
  exact fun x => (card_map _).trans (card_ball R s)

/-- Integer bound using a budget of k trials on the first s coordinates.
The two factors involving k count all tuples and the tuples missing one word. -/
theorem finite_recursion (R s t k : ℕ) :
    minimum R (s+t) * (2^s)^k ≤
      k*2^t*(2^s)^k + minimum R t * 2^s * (2^s-vol R s)^k := by
  obtain ⟨X,budget,miss⟩ := choose_centres R s k
  obtain ⟨B,basis,ord⟩ := attained R t
  obtain ⟨A,full,size⟩ := block_patch X basis
  rw [ord] at size
  have bound := patch_budget ((minimum_le full).trans size) budget miss
  simpa only [Nat.mul_assoc] using bound

#print axioms density_at_minimum
#print axioms card_ball
#print axioms finite_recursion

end Green40ArbitraryCoverMinimum
