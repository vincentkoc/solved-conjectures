import WeighingThreeEditCount

/-! Erasing arbitrary rows attains an exact repair cost of one third of the Gram energy. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset Matrix

variable {n : ℕ} {V U : Square n}

def eraseRows (V : Square n) (S : Finset (Fin n)) : Square n :=
  Matrix.of fun i j => if i∈S then 0 else V i j

theorem erased_ternary (hV : Ternary V) (S : Finset (Fin n)) : Ternary (eraseRows V S) := by
  intro i j
  by_cases h : i∈S
  · simp [eraseRows,h]
  · simpa [eraseRows,h] using hV i j

theorem erased_error (hv : IsWeighingMatrix 3 V) (S : Finset (Fin n)) (i j : Fin n) :
    gramError (eraseRows V S) i j=if i=j ∧ i∈S then -3 else 0 := by
  have h : Clean V i := by
    intro t
    have hh : gramError V=0 := by simp [gramError,hv.2]
    rw [hh]
    rfl
  have hd := dot_of_clean h j
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases he : i=j
  all_goals first | subst j; contradiction | simp [gramError,Matrix.mul_apply,Matrix.ofNat_apply,eraseRows,hi,hj,he,hd]
  subst j
  apply sub_eq_zero.mpr
  exact (dot_of_clean h i).trans (if_pos rfl)

theorem erased_energy (hv : IsWeighingMatrix 3 V) (S : Finset (Fin n)) :
    energy (eraseRows V S)=9*(S.card:ℤ) := by
  unfold energy
  have h (i : Fin n) : (∑ j,(gramError (eraseRows V S) i j)^2)=if i∈S then (9:ℤ) else 0 := by
    simp_rw [erased_error hv S]
    by_cases hi : i∈S
    · simp [hi,ite_pow,eq_comm]
    · simp [hi]
  simp_rw [h]
  simp [mul_comm]

theorem changed_erased (S : Finset (Fin n)) {i : Fin n} (hi : i∈S) :
    changedInRow (eraseRows V S) U i=support U i := by
  ext j
  simp [changedInRow,eraseRows,hi,support,ne_comm]

theorem exact_degree (hu : IsWeighingMatrix 3 U) (i : Fin n) : (support U i).card=3 := by
  apply clean_card hu.1
  intro j
  have h : gramError U=0 := by simp [gramError,hu.2]
  rw [h]
  rfl

theorem erased_lower (V : Square n) (hu : IsWeighingMatrix 3 U) (S : Finset (Fin n)) :
    3*S.card ≤ editCount (eraseRows V S) U := by
  calc
    _ = ∑ i∈S,(changedInRow (eraseRows V S) U i).card := by
      rw [sum_congr rfl (g:=fun _ => 3) (fun i hi => by rw [changed_erased S hi,exact_degree hu])]
      simp [mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem erased_distance (hv : IsWeighingMatrix 3 V) (S : Finset (Fin n)) :
    editCount (eraseRows V S) V=3*S.card := by
  have h (i : Fin n) : (changedInRow (eraseRows V S) V i).card=(if i∈S then 3 else 0) := by
    by_cases hi : i∈S
    · rw [changed_erased S hi,exact_degree hv,if_pos hi]
    · simp [changedInRow,eraseRows,hi]
  unfold editCount
  simp_rw [h]
  simp [mul_comm]

#print axioms WeighingMatrix.ThreeStability.erased_energy
#print axioms WeighingMatrix.ThreeStability.erased_lower
#print axioms WeighingMatrix.ThreeStability.erased_distance

end WeighingMatrix.ThreeStability
