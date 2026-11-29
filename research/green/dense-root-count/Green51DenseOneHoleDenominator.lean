import Green51OneDirectionBounds
import Green51HalfSizeExceptions

/-! # Bounds for the number of half-sized rows with one missing direction -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51BoundaryPairs Green51DirectionProfiles Green51SliceThreshold Green51ProfileLaws Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem pair_cost (m : ℕ) (hm : 16≤ m) : 2*(8*m)^2≤2^(2*m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 8*(n+1)≤2*(8*n) := by omega
    have b := Nat.pow_le_pow_left e 2
    calc
      2*(8*(n+1))^2 ≤ 4*(2*(8*n)^2) := by nlinarith only [b]
      _ ≤ 4*2^(2*n) := Nat.mul_le_mul_left _ ih
      _ = 2^(2*(n+1)) := by rw [show 2*(n+1)=2*n+2 by omega,pow_add]; ring

theorem positive_denominator {m : ℕ} (hm : 16≤ m) (ord : Fintype.card V=8*m) :
    2^(4*m)≤(uniqueRows V (4*m)).card ∧ (uniqueRows V (4*m)).card≤(8*m)*2^(4*m) := by
  have pos : 0<4*m := by omega
  have eq : incidence m (4*m)=(8*m-1)*2^(4*m) := by
    simp [incidence,base,show 2*(2*m)=4*m by omega]
  have bounds := finite_slice m (4*m) ord pos
  rw [eq,(upper_coefficients m).1] at bounds
  have b : (8*m-1).choose 2≤(8*m)^2 := (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (by omega) _)
  have small : 2*((8*m-1).choose 2*2^(2*m))≤2^(4*m) := calc
    _ = (2*(8*m-1).choose 2)*2^(2*m) := by ring
    _ ≤ 2^(2*m)*2^(2*m) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 b).trans (pair_cost m hm))
    _ = 2^(4*m) := by rw [←pow_add]; congr 1 <;> omega
  have big := Nat.mul_le_mul_right (2^(4*m)) (show 2≤8*m-1 by omega)
  exact ⟨by omega,((single_direction_bounds m (4*m) ord pos).1.trans bounds.1).trans
    (Nat.mul_le_mul_right _ (by omega))⟩

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.pair_cost
#print axioms Green51ExceptionalRoots.positive_denominator
