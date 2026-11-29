import Green53ShearedFrameFamilies

/-! # A common exceptional set for the sheared ranks and the direction caps -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

theorem layout_count (K n D r : ℕ) (rn : r ≤ n) :
    (univ.filter fun b : Fin K → Frame n => ¬clean_layout b D r).card*(2^n-1) ≤
      ((K+1)*2^(n/2)*((short_supports K n D).card+1) +
        K^2*(near_words n r).card^2)*Fintype.card (Fin K → Frame n) := by
  classical
  let all := Fintype.card (Fin K → Frame n)
  let R (o : Option (Fin K)) := univ.filter fun b : Fin K → Frame n =>
    with_pair o b∈core_failures (core_at n o) D
  let ranks := univ.biUnion R
  let cap := collision_frames K (near_words n r)
  let bad := univ.filter fun b : Fin K → Frame n => ¬clean_layout b D r
  have one (o : Option (Fin K)) : (R o).card*(2^n-1) ≤
      2^(n/2)*((short_supports K n D).card+1)*all := by
    have inject : (R o).card ≤ (core_failures (core_at n o) D).card :=
      card_le_card_of_injOn (with_pair o) (fun _ h => (mem_filter.mp h).2) (with_pair_involutive o).injective.injOn
    have first := (Nat.mul_le_mul_right _ inject).trans (core_trial_count (core_at n o) D)
    have next := (core_support_count (core_at n o) D).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (core_at_card n o)))
    exact first.trans (Nat.mul_le_mul_right _ next)
  have rankcost : ranks.card*(2^n-1) ≤ (K+1)*(2^(n/2)*((short_supports K n D).card+1)*all) := by
    simpa only [card_univ,Fintype.card_option,Fintype.card_fin] using
      union_trial_bound univ R ranks (2^n-1) _ (Subset.rfl) (fun o _ => one o)
  have notzero : (0 : Cube n) ∉ near_words n r := by simp [near_words,not_lt_of_ge rn]
  have capcost := simultaneous_cap_bound K _ notzero
  have incl : bad ⊆ ranks ∪ cap := by
    intro b hb
    by_contra h
    simp only [mem_union,not_or] at h
    apply (mem_filter.mp hb).2
    refine ⟨fun o => ?_,h.2⟩
    by_contra fail
    exact h.1 (mem_biUnion.mpr ⟨o,mem_univ _,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,fail⟩⟩⟩)
  have sz := Nat.mul_le_mul_right (2^n-1) ((card_le_card incl).trans (card_union_le _ _))
  change bad.card*(2^n-1) ≤ _
  rw [Nat.add_mul] at sz
  have budget := Nat.add_le_add rankcost capcost
  exact sz.trans (by simpa only [cap,all,Nat.add_mul,Nat.mul_assoc] using budget)

end Green53PairedComplements

#print axioms Green53PairedComplements.layout_count
