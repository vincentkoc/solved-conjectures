import Green51DirectionFrequencies

/-! # The edge, square, cube, and complete four-vertex graph -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Finset Polynomial
open scoped Polynomial
variable {I G : Type*} [AddCommGroup G] [Fintype I] [Fintype G] [DecidableEq G]

noncomputable def table {n : ℕ} (t : Fin n → ℕ) : ℕ[X] :=
  ∑ i : Fin n, monomial (i : ℕ) (t i)

theorem table_coeff {n k : ℕ} (t : Fin n → ℕ) :
    (table t).coeff k = if h : k<n then t ⟨k,h⟩ else 0 := by
  classical
  by_cases h : k<n
  · simp only [table, finsetSum_coeff, coeff_monomial, dif_pos h]
    rw [sum_eq_single (⟨k,h⟩ : Fin n)]
    · simp
    · intro i _ ne
      simp [show i.val≠k from fun eq => ne (Fin.ext eq)]
    · simp
  · simp only [table, finsetSum_coeff, coeff_monomial, dif_neg h]
    apply sum_eq_zero
    intro i _
    simp [Nat.ne_of_lt (show (i:ℕ)<k from lt_of_lt_of_le i.isLt (Nat.le_of_not_gt h))]

theorem of_table (a : I → G) {n : ℕ} (t : Fin n → ℕ) (cap : Fintype.card G<n)
    (values : ∀ k : Fin n, frequency a k=t k) : enumerator a=table t := by
  ext k
  rw [enumerator_coeff,table_coeff]
  split
  · rename_i h; exact values ⟨k,h⟩
  · rename_i h; exact frequency_above a (by omega)

def edgeCounts : Fin 3 → ℕ := ![1,2,0]
def squareCounts : Fin 5 → ℕ := ![1,4,2,0,0]
def cubeCounts : Fin 9 → ℕ := ![1,8,16,8,2,0,0,0,0]
def completeCounts : Fin 5 → ℕ := ![1,4,0,0,0]

theorem tiles : enumerator one = table edgeCounts ∧ enumerator two = table squareCounts ∧
    enumerator three = table cubeCounts ∧ enumerator triangle = table completeCounts := by
  refine ⟨of_table _ _ (by decide) ?_,of_table _ _ (by decide) ?_,
    of_table _ _ (by decide) ?_,of_table _ _ (by decide) ?_⟩ <;> decide +kernel

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.table
#print axioms Green51DirectionProfiles.table_coeff
#print axioms Green51DirectionProfiles.of_table
#print axioms Green51DirectionProfiles.edgeCounts
#print axioms Green51DirectionProfiles.squareCounts
#print axioms Green51DirectionProfiles.cubeCounts
#print axioms Green51DirectionProfiles.completeCounts
#print axioms Green51DirectionProfiles.tiles
