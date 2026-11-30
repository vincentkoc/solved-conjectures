import Green51SparseEventBudget
import Green51SparseBudgetPowers
import Green51SparseFlatEntropy
import Green51SidonFlatFamilies

/-! # Sparse binary graphs with positive-density doubles -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SparseFlatMatchings
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem cube_sample (m : ℕ) (large : 2^28 ≤ 2*m+6) :
    let d := 2*m+6
    ∃ A : Finset (Cube d), A.card = 2^m ∧ 2^d ≤ 512*(A+A).card ∧
      maxCosetDim F (Cube d) (↑(A+A):Set _) ≤ cut_dim d := by
  classical
  let d := 2*m+6
  let k := cut_dim d
  let t := 2^(k-1)
  let b := 4*(k+3)
  let U := Green51SidonThinning.targets k (univ : Finset (Cube d))
  have c (h : ℕ) : Fintype.card (Cube h) = 2^h := by simp [Cube,Fintype.card_pi]
  let e : Cube d ≃ Cube m × Cube (m+6) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,c,c,c,←pow_add]
    congr 1
    dsimp [d]
    omega)
  obtain ⟨twice,small,room,entropy⟩ := cutoff_parameters m large
  change 2*t=2^k at twice
  have fit : 2^d*2^k=(2*2^d)*t := by rw [←twice];ring
  have count : U.card ≤ 2^(d*(k+1)) := Green51SidonThinning.target_count ..
  have four : 4 ≤ 2^m := by
    have low : 2 ≤ m := by norm_num at large;omega
    exact Nat.pow_le_pow_right (by decide : 0<2) low
  obtain ⟨f,dense,avoid⟩ := avoid_dense e U (2^k) b t (2*2^d)
    (fun _ hu => (Green51SidonThinning.target_inside hu).1) room (by simpa only [c] using fit.le)
    (by rw [c];positivity) (by rwa [c])
    (by rw [c,c];exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 count)).trans (crowd_powers _ _ small))
    (by rw [c,c];exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 count)).trans (wedge_powers _ _ small))
    (by rw [c];exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 count)).trans (edge_powers _ _ _ entropy))
    (by rw [c,c,c];exact (tie_powers m).le)
  let A := sample e f
  refine ⟨A,by rw [sample_card,c],?_,?_⟩
  · rw [c] at dense
    have pow : 2^d=64*(2^m)^2 := by dsimp [d];rw [pow_add,←pow_mul,Nat.mul_comm 2 m];ring
    change _ ≤ 512*(A+A).card
    change (2^m)^2 ≤ 8*(A+A).card at dense
    rw [pow]
    omega
  · apply Green51ExponentialDensityRate.dimension_of_direction_bound
    intro W x inside
    by_contra! dim
    obtain ⟨T,hT,hit⟩ := Green51SidonThinning.witness_target (subset_univ (A+A)) W x dim inside
    exact avoid T hT hit

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.cube_sample
