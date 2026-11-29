import Green53LocalizedShiftCounts
import Green53CleanLayoutCount

/-! # Counting every possible bin choice and every exceptional parity row -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingShiftPairs
open scoped Classical

noncomputable def bin_failures (K n M t u : ℕ) [NeZero M] :=
  univ.filter fun b : Fin K → Frame n => ¬bin_ranks M t u b

theorem bin_rank_trials (K n M t u : ℕ) [NeZero M] :
    (bin_failures K n M t u).card*(2^n-1) ≤
      ((K+1)*M^K*(small_subsets (Fin n) u).card*2^(n/2+K*(n/M+1)+u)*
        ((short_supports K n t).card+1))*Fintype.card (Fin K → Frame n) := by
  classical
  let I := Option (Fin K) × (Fin K → Fin M)
  let S := (univ : Finset I) ×ˢ small_subsets (Fin n) u
  let all := Fintype.card (Fin K → Frame n)
  let C (a : I × Finset (Fin n)) := layout_core a.1.1 a.1.2 a.2
  let A (a : I × Finset (Fin n)) := univ.filter fun b : Fin K → Frame n =>
    with_pair a.1.1 b∈core_failures (C a) t
  let cost := 2^(n/2+K*(n/M+1)+u)*((short_supports K n t).card+1)*all
  have one (a) (ha : a∈S) : (A a).card*(2^n-1) ≤ cost := by
    have small := (mem_filter.mp (mem_product.mp ha).2).2
    have len : (C a).card ≤ n/2+K*(n/M+1)+u := (layout_core_card ..).trans (Nat.add_le_add_left small _)
    have inj : (A a).card≤(core_failures (C a) t).card := card_le_card_of_injOn (with_pair a.1.1)
      (fun _ h => (mem_filter.mp h).2) (with_pair_involutive _).injective.injOn
    have cnt := (Nat.mul_le_mul_right _ inj).trans (core_trial_count (C a) t)
    exact cnt.trans (Nat.mul_le_mul_right _ ((core_support_count ..).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) len))))
  have incl : bin_failures K n M t u ⊆ S.biUnion A := by
    intro b hb
    have fail := (mem_filter.mp hb).2
    simp only [bin_ranks,not_forall] at fail
    try push_neg at fail
    obtain ⟨o,f,E,small,h⟩ := fail
    exact mem_biUnion.mpr ⟨((o,f),E),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,small⟩⟩,
      mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
  have sz : S.card=(K+1)*M^K*(small_subsets (Fin n) u).card := by
    simp [S,I,Fintype.card_fun]
  have cnt := union_trial_bound S A _ (2^n-1) cost incl one
  simpa only [sz,cost,all,Nat.mul_assoc] using cnt

theorem joint_bin_trials (K n M t u : ℕ) [NeZero M] (un : u≤n) :
    ((bin_failures K n M t u) ∪ collision_frames K (near_words n u)).card*(2^n-1) ≤
      ((K+1)*M^K*(small_subsets (Fin n) u).card*2^(n/2+K*(n/M+1)+u)*
        ((short_supports K n t).card+1)+K^2*(near_words n u).card^2)*Fintype.card (Fin K → Frame n) := by
  have cap := simultaneous_cap_bound K (near_words n u) (by simp [near_words,not_lt_of_ge un])
  have bound := Nat.mul_le_mul_right (2^n-1) (card_union_le (bin_failures K n M t u) (collision_frames K (near_words n u)))
  rw [Nat.add_mul] at bound ⊢
  exact bound.trans (Nat.add_le_add (bin_rank_trials ..) cap)

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.bin_failures
#print axioms Green53GrowingShiftPairs.bin_rank_trials
#print axioms Green53GrowingShiftPairs.joint_bin_trials
