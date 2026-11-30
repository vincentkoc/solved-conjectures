import HosoyaProgressionRankIndices
import HosoyaDecimatedDivisorCoordinates
import HosoyaProgressionFixedCounts

/-! One coindex-dependent projective polynomial detects actual divisibility on a prescribed progression. -/
namespace Arxiv.«2211.10788».ProgressionDensities
open DicksonDivisors HosoyaCoindexFibres OddHosoyaAction
noncomputable section

theorem progression_hit_iff_projective {p : ℕ} [Fact p.Prime] (big : 11<p) (r d : ℕ) (pos : 0<d) :
    (∃ k, p∣lucasFibonacciSum (r+d*k)) ↔ 0<projectiveCount (coindex p*d) r p := by
  have hp := HosoyaGlobalRank.coindex_positive big
  have eq := upperProjectiveRootCount_ordinary (p:=p) (by omega) (by omega) r (coindex p*d) (Nat.mul_pos hp pos)
  dsimp only at eq
  rw [←torus_size big,decimated_exponent big d] at eq
  have gp : 0<(groupSize p).gcd (coindex p*d) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hp pos)
  rw [projectiveCount_eq,eq,prime_dvd_lucasFibonacciSum_on_progression_iff,
    if_neg (by omega : p≠5),and_iff_right (by omega : p≠11)]
  by_cases h : ((upperIndexStart (ZMod p) r)^fibonacciStepRank p d).im=0
  · simp only [if_pos h,iff_true_right gp]
    exact (coefficient_zero_iff p r _).mp h
  · simp only [if_neg h,lt_self_iff_false,iff_false]
    exact (coefficient_zero_iff p r _).not.mp h

#print axioms progression_hit_iff_projective
end
end Arxiv.«2211.10788».ProgressionDensities
