import Green51WeightedDirectionMasks

/-! # Coefficients count each possible outside-row size -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Finset Polynomial
open scoped Polynomial
variable {I G : Type*} [AddCommGroup G] [Fintype I] [Fintype G] [DecidableEq G]

def frequency (a : I → G) (k : ℕ) : ℕ :=
  (univ.filter fun f : Masks a => weight f.val = k).card

theorem enumerator_coeff (a : I → G) (k : ℕ) :
    (enumerator a).coeff k = frequency a k := by
  classical
  simp [enumerator, frequency, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm]
  congr 1
  ext f
  simp

theorem weight_bound {Y : Type*} [Fintype Y] (f : Y → Bool) : weight f ≤ Fintype.card Y := by
  calc
    weight f ≤ ∑ _x : Y, 1 := sum_le_sum fun x _ => by split <;> decide
    _ = _ := by simp

theorem frequency_above (a : I → G) {k : ℕ} (h : Fintype.card G < k) : frequency a k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  have eq := (mem_filter.mp hf).2
  exact (Nat.ne_of_lt ((weight_bound f.val).trans_lt h)) eq

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.frequency
#print axioms Green51DirectionProfiles.enumerator_coeff
#print axioms Green51DirectionProfiles.weight_bound
#print axioms Green51DirectionProfiles.frequency_above
