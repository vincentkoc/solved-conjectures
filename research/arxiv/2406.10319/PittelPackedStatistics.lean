import PittelColumnOccupancy
import PittelCoordinateCounts
import PittelEndpointBudget

/-! # The rank budget in terms of empty rows and missing columns -/

open Finset MeasureTheory ProbabilityTheory StableMarriage
open scoped ENNReal
namespace Arxiv.«2406.10319».RankCollisions

private theorem count_complement {n : ℕ} {Ω : Type*} (E : Fin n → Set Ω) (x : Ω)
    (s : Finset (Fin n)) (hs : ∀ i, x ∈ E i ↔ i ∉ s) :
    eventCount E x + s.card = n := by
  classical
  have f : (univ.filter (fun i => x ∈ E i)) = univ \ s := by ext i; simp [hs]
  change (∑ i, (E i).indicator (fun _ => (1:ℝ)) x)+_ = _
  simp only [Set.indicator,Finset.sum_boole,f]
  exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ s)).trans (card_univ.trans (Fintype.card_fin n))

theorem packed_rows {n : ℕ} (x : Rows n) :
    eventCount (coordinate (labelEvent none)) x + (activeRows (assemble n x).2).card = n := by
  apply count_complement
  intro i
  change rowLabel (x i) = none ↔ i ∉ activeRows (assemble n x).2
  rw [label_none]
  simp only [activeRows,mem_filter,mem_univ,true_and,not_nonempty_iff_eq_empty]
  constructor
  · intro h; simp [choices,assemble,h]
  · intro h
    funext j
    cases v : (x i).2 j with
    | false => rfl
    | true =>
      have mem : j ∈ choices ((assemble n x).2) i := mem_filter.mpr ⟨mem_univ _,v⟩
      rw [h] at mem; exact (notMem_empty j mem).elim

theorem packed_columns {n : ℕ} (x : Rows n) :
    eventCount absent x + (lastColumns (assemble n x).1 (assemble n x).2).card = n := by
  apply count_complement
  intro j
  classical
  change (∀ i, rowLabel (x i) ≠ some j) ↔ j ∉ lastColumns (assemble n x).1 (assemble n x).2
  constructor
  · intro h mem
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp mem).2
    exact h i hi
  · intro h i hi
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi⟩)


theorem edge_stat {n : ℕ} (A : Admissibility n) :
    eventCount (coordinate ({true}:Set Bool)) A = (edgeCount A:ℝ) := by
  classical
  simp only [eventCount,Fintype.sum_prod_type,edgeCount,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  change (∑ j, (coordinate {true} (i,j)).indicator (fun _ => (1:ℝ)) A) = _
  simp [Set.indicator,coordinate,choices]

theorem packed_endpoint {n : ℕ} {p : unitInterval} {ε : ℝ} (x : Rows n)
    (h : assemble n x ∈ hyperbolaEvent n p ε) :
    (3/2-ε)*Real.sqrt ((p:ℝ)*(n:ℝ)^3) ≤ edgeCount (assemble n x).2 +
      eventCount (coordinate (labelEvent none)) x - eventCount absent x := by
  linarith only [endpoint_budget h,packed_rows x,packed_columns x]

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.packed_rows
#print axioms Arxiv.«2406.10319».RankCollisions.packed_columns
#print axioms Arxiv.«2406.10319».RankCollisions.edge_stat
#print axioms Arxiv.«2406.10319».RankCollisions.packed_endpoint
