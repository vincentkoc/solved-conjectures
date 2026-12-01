import Green51UniformTraceLabelLaw

/-! # Rank-deficient tuples in an independently thinned binary sample -/

open scoped Pointwise

open Finset Green51FibreBalance Green51BalancedOmissions Green51SparseOrbitCounts Green51LabelledOmissions
open scoped Classical BigOperators

namespace Green51LabelledCoverPaths

theorem marked_union {X ι : Type*} [Fintype X] (S : Finset ι) (P : ι → X → Prop) :
    event_mean (fun x => ∃ a∈S,P a x) ≤ ∑ a∈S,event_mean (P a) := by
  classical
  unfold event_mean
  rw [←finite_mean_sum]
  apply finite_mean_mono
  intro x
  by_cases h : ∃ a∈S,P a x
  · rw [if_pos h]
    obtain ⟨a,ha,hit⟩ := h
    have one := single_le_sum (f:=fun b => if P b x then (1:ℝ) else 0)
      (fun b _ => by split_ifs <;> norm_num) ha
    simpa only [if_pos hit] using one
  · rw [if_neg h]
    exact sum_nonneg (fun a _ => by split_ifs <;> norm_num)

variable {V : Type*} [AddCommGroup V] [Module F V]

noncomputable def badDraws (D : Finset V) (r : ℕ) : Finset (Fin r → V) :=
  (distinctDraws D r).filter (fun x => tupleRank x<r)

theorem bad_draw_count (D : Finset V) (r : ℕ) :
    (badDraws D r).card ≤ ∑ d∈range r,patternCount r d*D.card^d := by
  classical
  have sub : badDraws D r ⊆ (range r).biUnion (rankRows D r) := by
    intro x hx
    obtain ⟨inside,rank⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨tupleRank x,mem_range.mpr rank,
      (rank_row_mem _ _).mpr ⟨((distinct_draws_mem _ _).mp inside).1,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun d _ => rank_row_count D r d)))

theorem dependent_bernoulli [Fintype V] (D : Finset V) (r n : ℕ) :
    event_mean (fun u => ∃ x∈badDraws D r,tupleSet x ⊆ coinSet D n u) ≤
      (∑ d∈range r,(patternCount r d:ℝ)*(D.card:ℝ)^d)*(rate n)^r := by
  classical
  apply (marked_union (badDraws D r) (fun x u => tupleSet x ⊆ coinSet D n u)).trans
  calc
    _ = ∑ _∈badDraws D r,(rate n)^r := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp (tuple_in_draw (mem_filter.mp hx).1)
      have c := coin_inclusion D (tupleSet x) sub n
      rw [sz] at c
      exact (inclusion_fintype _ _ _ _).trans c
    _ = ((badDraws D r).card:ℝ)*(rate n)^r := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by unfold rate;positivity)
      exact_mod_cast bad_draw_count D r

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.marked_union
#print axioms Green51LabelledCoverPaths.badDraws
#print axioms Green51LabelledCoverPaths.bad_draw_count
#print axioms Green51LabelledCoverPaths.dependent_bernoulli
