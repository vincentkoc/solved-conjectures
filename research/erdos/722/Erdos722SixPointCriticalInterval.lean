import Erdos722CriticalPolynomialInterval
import Erdos722ProjectiveSublines

/-! A six-point-block family with a growing critical intersection interval and partial point prescriptions. -/
namespace Erdos722.CriticalPrescriptions
open Finset Equiv GlobalOverlap
noncomputable section

theorem six_point_cost (d b : ℕ) (small : b < 5^d) :
    seedFactor 3*(b+1)^3 < 5^(3*d+16)+1 := by
  have fixed : seedFactor 3 ≤ 5^16 := by decide
  have prod := Nat.mul_le_mul fixed (Nat.pow_le_pow_left small 3)
  have eq : 5^16*(5^d)^3 = 5^(3*d+16) := by rw [← pow_mul,← pow_add];congr 1; omega
  exact Nat.lt_succ_of_le (prod.trans_eq eq)

theorem six_point_critical_family (a : ℕ) :
    let v := 5^(3*a+16)+1
    (∃ D : Finset (Finset (Fin v)), D.IsBlockDesign 3 6) ∧
    ∀ D K : Finset (Finset (Fin v)), D.IsBlockDesign 3 6 → K.IsBlockDesign 3 6 →
      (∀ j < 5^a, ∃ g : Perm (Fin v), common D K g = j ∧
        Set.Pairwise (↑(D.image (map g.toEmbedding) ∩ K) : Set (Finset (Fin v))) Disjoint) ∧
      ∀ (U : Finset (Fin v)) (f : Perm (Fin v)) (j : ℕ), U.card+j < 5^a →
        ∃ g : Perm (Fin v), (∀ x ∈ U, g x = f x) ∧ common D K g = (matchedInside D K U f).card+j ∧
          matchedInside D K U f ⊆ sourceHits D K g ∧
          Set.Pairwise (↑(sourceHits D K g \ matchedInside D K U f) : Set (Finset (Fin v))) Disjoint ∧
          ∀ B ∈ sourceHits D K g \ matchedInside D K U f, Disjoint B U := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · simpa using Sublines.exists_prime_power_subline_design 5 1 (3*a+16) (by decide) (by omega)
  · intro D K d e
    constructor
    · intro j small
      exact critical_disjoint_interval (t := 3) d e (by decide) j (six_point_cost a j small)
    · intro U f j small
      exact prescribed_critical_interval (t := 3) d e (by decide) U f j (six_point_cost a _ small)

#print axioms six_point_cost
#print axioms six_point_critical_family
end
end Erdos722.CriticalPrescriptions
