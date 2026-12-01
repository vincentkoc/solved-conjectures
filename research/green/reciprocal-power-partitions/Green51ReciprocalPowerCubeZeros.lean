import Green51ReciprocalPowerNumerators
import Green51RegularDirectionCounts

/-! # Zero counts on cubes with independent directions -/

open scoped Pointwise

open Finset Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReciprocalPowers

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem regular_sum (f : K → K) (s : ℕ) (h : Fin s → K)
    (regular : Green51ReciprocalCubes.numerator s h ≠ 0) (x : K) :
    cubeSum f s h x = ∑ v∈zeros s h,f (x+v) := by
  classical
  induction s generalizing x with
  | zero =>
    have z : zeros 0 h = {0} := by ext v; rw [mem_zeros,mem_singleton]; rfl
    simp [z,cubeSum]
  | succ s ih =>
    change Green51ReciprocalCubes.numerator s (Fin.tail h)*subspaceMap s (Fin.tail h) (h 0)≠0 at regular
    rw [cubeSum,ih (Fin.tail h) (left_ne_zero_of_mul regular),ih (Fin.tail h) (left_ne_zero_of_mul regular),
      extend_zeros,sum_union (separate_translate _ _ _ (right_ne_zero_of_mul regular)),
      Finset.sum_image (fun _ _ _ _ eq => add_right_cancel eq)]
    congr 1
    apply sum_congr rfl
    intro v _
    rw [add_assoc,add_comm (h 0) v]

theorem regular_zeros (j : ℕ) (pos : 0<j) (s : ℕ) (h : Fin s → K) (regular : Green51ReciprocalCubes.numerator s h ≠ 0) :
    (univ.filter (fun x => cubeSum (fun y : K => y⁻¹^j) s h x = 0)).card ≤ (2^s-1)*j+2^s := by
  classical
  have size := regular_kernel_card s h regular
  have enough : (zeros s h).Nonempty := card_pos.mp (size ▸ pow_pos (by decide) s)
  have count := zero_count (j := j) enough pos
  rw [size] at count
  simpa only [regular_sum _ s h regular,CharTwo.sub_eq_add] using count

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.regular_sum
#print axioms Green51ReciprocalPowers.regular_zeros
