import Green47LocalSquareDeficit

/-! Exact missing-square count for a saturated footprint. The critical value
zero accounts for the one extra place beyond the nonzero squares. -/

namespace Green47SaturatedResidueCounts

open Finset Green47LocalSquareDeficit

noncomputable def outside {p : ℕ} (R : Finset (ZMod p)) : Finset (ZMod p) :=
  open Classical in R.filter (fun x => ¬IsSquare x)

theorem account {p : ℕ} [NeZero p] (R : Finset (ZMod p)) :
    R.card+((squares p) \ R).card =
      (squares p).card+(outside R).card+(if (0:ZMod p)∈R then 1 else 0) := by
  classical
  have each (x : ZMod p) (_ : x∈R) : (1:ℕ) = (if x∈squares p then 1 else 0)+
      (if ¬IsSquare x then 1 else 0)+(if x=0 then 1 else 0) := by
    by_cases hz : x=0
    · simp [hz,squares]
    by_cases hs : IsSquare x <;> simp [squares,hz,hs]
  have h := sum_congr (s₁ := R) rfl each
  have sumR : R.card=(squares p ∩ R).card+(outside R).card+(if (0:ZMod p)∈R then 1 else 0) := by
    simp only [sum_add_distrib,Finset.sum_boole] at h
    have one : (R.filter (fun x => x=0)).card = (if (0:ZMod p)∈R then 1 else 0) := by
      rw [Finset.card_filter]; simp
    simp [outside,filter_mem_eq_inter,inter_comm,one] at h ⊢
    convert! h using 2 <;> congr 2
    ext x; simp
  have rest := card_sdiff_add_card_inter (squares p) R
  omega

theorem exact_missing {p : ℕ} [Fact p.Prime] (odd : p≠2) (R : Finset (ZMod p))
    (cap : R.card ≤ (p+1)/2)
    (full : ¬squares p ⊆ R → (p+1)/2 ≤ R.card)
    (zero : (outside R).Nonempty → (0:ZMod p) ∉ R) :
    ((squares p) \ R).card=(outside R).card-1 := by
  classical
  have tally := account R
  have sq := square_count p odd
  by_cases sub : squares p ⊆ R
  · rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at tally ⊢
    split at tally <;> omega
  have filled := full sub
  by_cases on : (outside R).Nonempty
  · rw [if_neg (zero on)] at tally; omega
  · rw [not_nonempty_iff_eq_empty.mp on,card_empty] at tally ⊢
    split at tally <;> omega

end Green47SaturatedResidueCounts

#print axioms Green47SaturatedResidueCounts.outside
#print axioms Green47SaturatedResidueCounts.account
#print axioms Green47SaturatedResidueCounts.exact_missing
