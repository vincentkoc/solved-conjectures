import Green53CentralSlabExamples

/-! # Binary threshold expansion of bounded integer columns -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53Threshold
open scoped Classical
abbrev F := ZMod 2

def thresholdBit (D : ℕ) (a : ℤ) (l : Fin (2*D)) : F :=
  if l.val < (a+(D:ℤ)).toNat then 0 else 1

theorem threshold_sum (D : ℕ) (a : ℤ) (lo : -(D:ℤ) ≤ a) (hi : a ≤ (D:ℤ)) :
    ∑ l : Fin (2*D), spin (thresholdBit D a l) = 2*(a:ℝ) := by
  classical
  let u := (a+(D:ℤ)).toNat
  have flip : (u:ℤ)=a+(D:ℤ) := Int.toNat_of_nonneg (by omega)
  have cap : u≤2*D := by omega
  have hits : (univ.filter (fun l : Fin (2*D) => l.val<u)).card = u := by
    apply Eq.trans (b:= (range u).card) _ (card_range u)
    apply card_bij (fun l _ => l.val)
    · intro l hl; exact mem_range.mpr (mem_filter.mp hl).2
    · intro i _ j _ eq; exact Fin.ext eq
    · intro v hv
      have small := mem_range.mp hv
      exact ⟨⟨v,small.trans_le cap⟩,mem_filter.mpr ⟨mem_univ _,small⟩,rfl⟩
  have row (l : Fin (2*D)) (_ : l∈(univ : Finset (Fin (2*D)))) :
      spin (thresholdBit D a l) = (if l.val<u then 2 else 0)-1 := by
    by_cases h : l.val < u <;> norm_num [thresholdBit,u,spin] at h ⊢ <;> split_ifs <;> norm_num <;> omega
  have equal : (u:ℝ)=(a:ℝ)+D := by exact_mod_cast flip
  rw [sum_congr rfl row,sum_sub_distrib,←sum_filter]
  simp [hits]
  linarith
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.F
#print axioms Green53SparseFrameReadings.thresholdBit
#print axioms Green53SparseFrameReadings.threshold_sum
