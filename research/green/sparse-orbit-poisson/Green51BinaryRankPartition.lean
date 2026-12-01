import Green51RankStratifiedPatternCounts
import Green51OrderedCellSamples

/-! # Counting the full-rank part of an ordered sample -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {V : Type*} [AddCommGroup V] [Module F V]

theorem draw_mem (D : Finset V) {r : ℕ} (x : Fin r → V) :
    x∈draws D r ↔ ∀ i,x i∈D := Fintype.mem_piFinset

theorem rank_row_mem (D : Finset V) {r d : ℕ} (x : Fin r → V) :
    x∈rankRows D r d ↔ (∀ i,x i∈D) ∧ tupleRank x=d := by
  classical
  simp only [rankRows,mem_filter,draw_mem]

theorem distinct_row_mem (D : Finset V) {r d : ℕ} (x : Fin r → V) :
    x∈distinctRows D r d ↔ x∈rankRows D r d ∧ Function.Injective x ∧ ∀ i,x i≠0 := by
  classical
  simp only [distinctRows,mem_filter]

theorem rank_le_length {r : ℕ} (x : Fin r → V) : tupleRank x≤r := by
  obtain ⟨d,dim,b,_⟩ := basis_pattern x
  have h := Fintype.card_le_of_injective b b.injective
  simpa only [Fintype.card_fin,dim,tupleRank] using h

theorem full_rank_distinct {r : ℕ} (x : Fin r → V) (full : tupleRank x=r) :
    Function.Injective x ∧ ∀ i,x i≠0 := by
  obtain ⟨d,dim,b,ind,_⟩ := basis_pattern x
  have dr : d=r := dim.trans full
  clear dim
  subst d
  have onto : Function.Surjective b := Finite.surjective_of_injective b.injective
  constructor
  · intro i j h
    obtain ⟨s,rfl⟩ := onto i
    obtain ⟨t,rfl⟩ := onto j
    exact congrArg b (ind.injective h)
  · intro i
    obtain ⟨j,rfl⟩ := onto i
    exact ind.ne_zero j

theorem rank_card_partition (D : Finset V) (r : ℕ) :
    (draws D r).card=∑ d∈range (r+1),(rankRows D r d).card := by
  classical
  have forward : ∀ x∈draws D r,tupleRank x∈range (r+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (rank_le_length x))
  simpa [rankRows] using
    (sum_fiberwise_of_maps_to forward (fun _ => (1:ℕ))).symm

noncomputable def patternCount (r d : ℕ) := Fintype.card (Fin r → Finset (Fin d))

theorem rank_card_sandwich (D : Finset V) (r : ℕ) :
    (rankRows D r r).card≤D.card^r ∧
      D.card^r≤(rankRows D r r).card+∑ d∈range r,patternCount r d*D.card^d := by
  classical
  constructor
  · rw [←draws_card D r]
    exact card_le_card (filter_subset ..)
  · rw [←draws_card D r,rank_card_partition,sum_range_succ,add_comm]
    exact Nat.add_le_add_left (sum_le_sum (fun d _ => rank_row_count D r d)) _

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.draw_mem
#print axioms Green51SparseOrbitCounts.rank_row_mem
#print axioms Green51SparseOrbitCounts.distinct_row_mem
#print axioms Green51SparseOrbitCounts.rank_le_length
#print axioms Green51SparseOrbitCounts.full_rank_distinct
#print axioms Green51SparseOrbitCounts.rank_card_partition
#print axioms Green51SparseOrbitCounts.patternCount
#print axioms Green51SparseOrbitCounts.rank_card_sandwich
