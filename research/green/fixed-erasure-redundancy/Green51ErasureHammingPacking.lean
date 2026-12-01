import Green51ShortShearBudgets
import Green50BCH

/-! # The sphere-packing bound for physical shear budgets -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShortErasureBudgets Green51ShearErasureCodes
open Green50Sharp Green50Downsets
open scoped Classical BigOperators Pointwise

namespace Green51FixedErasureRedundancy

theorem small_sums_injective {n b r : ℕ} (H : Fin n → Bits b) (good : detects H (2*r)) :
    Set.InjOn (syndrome H) (↑(Green50Sharp.ball n r) : Set (Bits n)) := by
  classical
  intro x hx y hy eq
  have bound := (detects_ker H (2*r)).mp good
  have sum : x+y ∈ 2 • Green50Sharp.ball n r := by
    rw [two_nsmul];exact add_mem_add hx hy
  have small := Green50Sharp.weight_of_mem_sum sum
  have vanish : syndrome H (x+y)=0 := by rw [map_add,eq,ZModModule.add_self]
  have z : x+y=0 := by
    by_contra non
    exact (Nat.not_lt_of_ge small) (bound _ vanish non)
  calc
    x = -y := eq_neg_of_add_eq_zero_left z
    _ = y := ZModModule.neg_eq_self _

theorem hamming_bound {n s r : ℕ} (good : feasible n s (2*r)) :
    volume n r≤2^(n-s) := by
  obtain ⟨_,H,det⟩ := (matrix_iff_checks n s (2*r)).mp good
  have inject := small_sums_injective H det
  have h : (Green50Sharp.ball n r).card≤Fintype.card (Bits (n-s)) := by
    rw [←card_image_of_injOn inject]
    exact card_le_univ _
  simpa [Green50HammingDensity.ball_count,volume,Bits,Fintype.card_fun,ZMod.card] using h

end Green51FixedErasureRedundancy

#print axioms Green51FixedErasureRedundancy.small_sums_injective
#print axioms Green51FixedErasureRedundancy.hamming_bound
