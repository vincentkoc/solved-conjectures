import Erdos722PairedSubsetRatio
import Erdos722RegularBlockCosets

/-! A uniform self-match bound for every nonidentity right translation. -/
namespace Erdos722.RegularPacking
open Finset
open scoped Classical
noncomputable section

theorem choose_rank_mono {n a b : ℕ} (lo : a≤b) (hi : b≤n/2) :
    n.choose a ≤ n.choose b := by
  revert hi
  induction b,lo using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ b h ih => exact fun hb => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem coset_binomial_ratio {v k r : ℕ} (large : 6≤k) (room : 2*k≤v) (period : 2≤r) :
    ((v/r).choose (k/r):ℝ)/(v.choose k:ℝ) ≤
      15 / ((2*((v/2:ℕ):ℝ)-1)*(2*((v/2:ℕ):ℝ)-3)*(2*((v/2:ℕ):ℝ)-5)) := by
  have numerator : (v/r).choose (k/r) ≤ (v/2).choose (k/2) := by
    exact (Nat.choose_le_choose _ (Nat.div_le_div_left period (by decide))).trans
      (choose_rank_mono (Nat.div_le_div_left period (by decide)) (by omega))
  have denominator : (2*(v/2)).choose (2*(k/2)) ≤ v.choose k := by
    exact (Nat.choose_le_choose _ (by omega)).trans (choose_rank_mono (by omega) (by omega))
  have pos : 0<(((2*(v/2)).choose (2*(k/2)):ℕ):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2*(k/2)≤2*(v/2))
  calc
    _ ≤ pairedRatio (v/2) (k/2) := by
      unfold pairedRatio
      exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast numerator) pos (by exact_mod_cast denominator)
    _ ≤ pairedRatio (v/2) 3 := paired_ratio_le_three (by omega) (by omega)
    _ = _ := paired_ratio_three (by omega)

theorem regular_self_ratio {G : Type*} [Group G] [Fintype G] {g : G} (nontrivial : g≠1)
    {k : ℕ} (large : 6≤k) (room : 2*k≤Fintype.card G) :
    ((fixedBlocks g k).card:ℝ)/((Fintype.card G).choose k:ℝ) ≤
      15 / ((2*((Fintype.card G/2:ℕ):ℝ)-1)*(2*((Fintype.card G/2:ℕ):ℝ)-3)*
        (2*((Fintype.card G/2:ℕ):ℝ)-5)) := by
  have pos := orderOf_pos g
  have ne : orderOf g≠1 := fun e => nontrivial (orderOf_eq_one_iff.mp e)
  exact (div_le_div_of_nonneg_right (by exact_mod_cast fixed_blocks_card_le g k)
    (Nat.cast_nonneg _)).trans (coset_binomial_ratio large room (by omega))

#print axioms choose_rank_mono
#print axioms coset_binomial_ratio
#print axioms regular_self_ratio
end
end Erdos722.RegularPacking
