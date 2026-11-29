import Erdos722DisjointIntersectionInterval
import Erdos722ProjectiveSublines

/-! An explicit cubic-root-length interval of disjoint common-block counts on Witt subline orders. -/
namespace Erdos722.PrescribedPacking
open Finset Equiv GlobalOverlap
noncomputable section

/-- On order `7^(3*d+18)+1`, every two eight-point-block Steiner systems admit each count below
`7^d`, with all common blocks pairwise disjoint. Witt's sublines supply an input at every order. -/
theorem eight_point_subline_interval (d : ℕ) :
    let v := 7^(3*d+18)+1
    (∃ D : Finset (Finset (Fin v)),D.IsBlockDesign 3 8) ∧
    ∀ D K : Finset (Finset (Fin v)),D.IsBlockDesign 3 8 → K.IsBlockDesign 3 8 →
      ∀ j<7^d,∃ g : Perm (Fin v),common D K g=j ∧
        Set.Pairwise (↑(D.image (map g.toEmbedding)∩K) : Set (Finset (Fin v))) Disjoint := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · simpa using Sublines.exists_prime_power_subline_design 7 1 (3*d+18) (by decide) (by omega)
  · intro D K design target j hj
    have three : (7^d:ℕ)^3*7^18=7^(3*d+18) := by rw [←pow_mul,←pow_add,Nat.mul_comm d 3]
    have factor : intervalFactor 3 8≤7^18 := by decide
    have room : intervalFactor 3 8*(j+1)^3≤(7^d)^3*7^18 :=
      (Nat.mul_le_mul factor (Nat.pow_le_pow_left hj 3)).trans_eq (Nat.mul_comm ..)
    rw [three] at room
    have base : (32:ℕ)≤7^18 := by decide
    have grow : (7:ℕ)^18≤7^(3*d+18) := Nat.pow_le_pow_right (by decide) (by omega)
    exact disjoint_intersection_interval design target (by decide) (by decide)
      (by omega) j (Nat.lt_succ_of_le room)

#print axioms eight_point_subline_interval
end
end Erdos722.PrescribedPacking
