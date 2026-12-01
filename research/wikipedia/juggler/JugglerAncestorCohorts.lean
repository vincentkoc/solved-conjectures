import JugglerEvenPreimages

/-! Iterated even predecessors with uniform lower cardinality and a common stopping tail. -/

set_option pp.fullNames true

namespace JugglerConjecture.EvenPreimages

def cohort (m : ℕ) : ℕ → Finset ℕ
  | 0 => {m}
  | k + 1 => (cohort m k).biUnion children

theorem cohort_spec {m k n : ℕ} (h : n ∈ cohort m k) :
    m ^ 2 ^ k ≤ n ∧ n < (m + 1) ^ 2 ^ k ∧ jugglerStep^[k] n = m := by
  induction k generalizing n with
  | zero =>
    have he : n = m := Finset.mem_singleton.mp h
    simp [he]
  | succ k ih =>
    obtain ⟨a, ha, hn⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hl, hu, hj⟩ := ih ha
    obtain ⟨h₁, h₂, hs⟩ := child_bounds hn
    rw [pow_succ 2 k, pow_mul, pow_mul, Function.iterate_succ_apply, hs]
    exact ⟨(Nat.pow_le_pow_left hl 2).trans h₁,
      h₂.trans_le (Nat.pow_le_pow_left hu 2), hj⟩

theorem card_cohort (m k : ℕ) :
    m ^ (2 ^ k - 1) ≤ (cohort m k).card := by
  induction k with
  | zero => simp [cohort]
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    have he : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [pow_succ]; omega
    rw [he, pow_add]
    calc
      _ ≤ (cohort m k).card * m ^ 2 ^ k := Nat.mul_le_mul_right _ ih
      _ = ∑ _a ∈ cohort m k, m ^ 2 ^ k := by simp
      _ ≤ ∑ a ∈ cohort m k, (children a).card := by
        exact Finset.sum_le_sum fun a ha => (card_children a).symm ▸ (cohort_spec ha).1
      _ = (cohort m (k + 1)).card := by
        exact (Finset.card_biUnion fun _ _ _ _ hab => children_disjoint hab).symm

theorem cohort_hits_one {m t : ℕ} (hm : jugglerStep^[t] m = 1) {k n : ℕ}
    (hn : n ∈ cohort m k) : jugglerStep^[k + t] n = 1 := by
  rw [Nat.add_comm, Function.iterate_add_apply, (cohort_spec hn).2.2, hm]

#print axioms JugglerConjecture.EvenPreimages.cohort_spec
#print axioms JugglerConjecture.EvenPreimages.card_cohort
#print axioms JugglerConjecture.EvenPreimages.cohort_hits_one

end JugglerConjecture.EvenPreimages
