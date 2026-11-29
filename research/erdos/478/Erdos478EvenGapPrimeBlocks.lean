import Erdos478GapVariance
import Erdos478EvenGapRadicands

/-! Finite blocks of large primes with bounded reciprocal mass and separated gap radicands. -/
namespace Erdos478.EvenGapBlocks
open Finset GapVariance EvenGapRadicand
noncomputable section

theorem weight_bounds (r : Nat.Primes) : 0<weight r ∧ weight r≤1 := by
  have pos : 0<(r.val:ℝ) := by exact_mod_cast r.property.pos
  exact ⟨one_div_pos.mpr pos,(div_le_iff₀ pos).mpr (by simpa using
    (show (1:ℝ)≤r.val by exact_mod_cast r.property.one_le))⟩

private theorem trim (S : Finset Nat.Primes) (big : 1≤mass S) :
    ∃ T⊆S, 1≤mass T ∧ mass T≤2 := by
  classical
  by_cases ok : mass S≤2
  · exact ⟨S,Subset.rfl,big,ok⟩
  have nonempty : S.Nonempty := by
    by_contra! h
    norm_num [h,mass] at big
  obtain ⟨r,hr⟩ := nonempty
  have eq : mass (S.erase r)+weight r=mass S := sum_erase_add _ _ hr
  obtain ⟨T,sub,lo,hi⟩ := trim (S.erase r) (by linarith [(weight_bounds r).2])
  exact ⟨T,sub.trans (erase_subset ..),lo,hi⟩
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hr

theorem exists_block (C : ℕ) : ∃ T : Finset Nat.Primes,
    (∀ r∈T, C<r.val) ∧ 1≤mass T ∧ mass T≤2 := by
  let small := (range (C+1)).subtype Nat.Prime
  obtain ⟨S,hS⟩ := unbounded_mass (1+mass small)
  have part : mass S = mass (S.filter fun r => r.val≤C) + mass (S.filter fun r => ¬r.val≤C) :=
    (sum_filter_add_sum_filter_not ..).symm
  have le : mass (S.filter fun r => r.val≤C) ≤ mass small := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro r hr
      exact mem_subtype.mpr (mem_range.mpr (by have := (mem_filter.mp hr).2;omega))
    · intro r _ _
      exact (weight_bounds r).1.le
  obtain ⟨T,sub,lo,hi⟩ := trim (S.filter fun r => ¬r.val≤C) (by linarith)
  exact ⟨T,fun r hr => lt_of_not_ge (mem_filter.mp (sub hr)).2,lo,hi⟩

private def select (C : ℕ) := (exists_block C).choose

private def threshold : ℕ → ℕ
  | 0 => 4
  | n+1 => max (threshold n) ((select (threshold n)).sup (fun r => max r.val (radicand r.val)))

def block (n : ℕ) := select (threshold n)

theorem block_mass (n : ℕ) : 1≤mass (block n) ∧ mass (block n)≤2 :=
  (exists_block (threshold n)).choose_spec.2

private theorem increasing : Monotone threshold :=
  monotone_nat_of_le_succ (fun _ => le_max_left ..)

theorem member_large {i : ℕ} {r : Nat.Primes} (hr : r∈block i) : 5≤r.val := by
  have low : 4≤threshold i := increasing (Nat.zero_le i)
  have := (exists_block (threshold i)).choose_spec.1 r hr
  omega

theorem member_separated {i j : ℕ} (ij : i<j) {r s : Nat.Primes} (hr : r∈block i)
    (hs : s∈block j) : r.val<s.val ∧ radicand r.val≤2*s.val := by
  have last : max r.val (radicand r.val) ≤ threshold (i+1) :=
    (le_sup (f:=fun t : Nat.Primes => max t.val (radicand t.val)) hr).trans (le_max_right ..)
  have next := increasing (show i+1≤j by omega)
  have cut := (exists_block (threshold j)).choose_spec.1 s hs
  omega

#print axioms exists_block
#print axioms block_mass
#print axioms member_separated
end
end Erdos478.EvenGapBlocks
