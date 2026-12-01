import Mathlib

/-! # Zero counts for reciprocal powers translated by distinct poles -/

open scoped Pointwise

open Finset Polynomial
open scoped Classical BigOperators

namespace Green51ReciprocalPowers

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def numerator (S : Finset K) (j : ℕ) : K[X] :=
  ∑ a∈S, ∏ v∈S.erase a,(X-C v)^j

theorem value_at_pole (S : Finset K) {a : K} (ha : a∈S) {j : ℕ} (pos : 0 < j) :
    (numerator S j).eval a = ∏ v∈S.erase a,(a-v)^j := by
  classical
  simp only [numerator,eval_finsetSum,eval_prod,eval_pow,eval_sub,eval_X,eval_C]
  apply sum_eq_single a
  · intro v hv ne
    apply prod_eq_zero (mem_erase.mpr ⟨ne.symm,ha⟩)
    simp [pos.ne']
  · exact fun absent => (absent ha).elim

theorem numerator_nonzero {S : Finset K} (nonempty : S.Nonempty) {j : ℕ} (pos : 0 < j) :
    numerator S j ≠ 0 := by
  obtain ⟨a,ha⟩ := nonempty
  have good := value_at_pole S ha pos
  intro eq
  rw [eq,eval_zero] at good
  exact (prod_ne_zero_iff.mpr (fun v hv => pow_ne_zero j
    (sub_ne_zero.mpr (ne_of_mem_erase hv).symm))) good.symm

theorem numerator_degree (S : Finset K) (j : ℕ) :
    (numerator S j).natDegree ≤ (S.card-1)*j := by
  classical
  unfold numerator
  apply natDegree_sum_le_of_forall_le
  intro a ha
  apply le_trans (natDegree_prod_le _ _)
  simp [card_erase_of_mem ha]

theorem rational_value (S : Finset K) (j : ℕ) {x : K} (outside : x∉S) :
    (∑ a∈S,(x-a)⁻¹^j)*(∏ v∈S,(x-v)^j) = (numerator S j).eval x := by
  classical
  simp only [numerator,eval_finsetSum,eval_prod,eval_pow,eval_sub,eval_X,eval_C,sum_mul]
  apply sum_congr rfl
  intro a ha
  have ne : x-a ≠ 0 := sub_ne_zero.mpr (fun eq => outside (eq ▸ ha))
  rw [←mul_prod_erase S (fun v => (x-v)^j) ha,←mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ ne),one_mul]

theorem zero_count [Fintype K] {S : Finset K} (nonempty : S.Nonempty) {j : ℕ} (pos : 0 < j) :
    (univ.filter (fun x : K => (∑ a∈S,(x-a)⁻¹^j) = 0)).card ≤ (S.card-1)*j+S.card := by
  classical
  let Z := univ.filter (fun x : K => x∉S ∧ (∑ a∈S,(x-a)⁻¹^j)=0)
  have vanish (x : K) (hx : x∈Z) : (numerator S j).eval x = 0 := by
    obtain ⟨out,val⟩ := (mem_filter.mp hx).2
    rw [←rational_value S j out,val,zero_mul]
  have bound : Z.card ≤ (numerator S j).natDegree := by
    by_contra! large
    exact numerator_nonzero nonempty pos (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z vanish large)
  have sub : univ.filter (fun x : K => (∑ a∈S,(x-a)⁻¹^j)=0) ⊆ Z ∪ S := by
    intro x hx
    by_cases ins : x∈S
    · exact mem_union_right _ ins
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ins,(mem_filter.mp hx).2⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (bound.trans (numerator_degree S j)) _))

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.value_at_pole
#print axioms Green51ReciprocalPowers.numerator_nonzero
#print axioms Green51ReciprocalPowers.numerator_degree
#print axioms Green51ReciprocalPowers.rational_value
#print axioms Green51ReciprocalPowers.zero_count
