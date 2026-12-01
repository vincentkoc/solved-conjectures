import Erdos478CommonLogarithmicMasks
import Erdos478SparsePrimeImageEstimator

/-! One mask estimates the factorial images in all eligible intervals and
all integer moduli using logarithmically many smoothing steps. -/
namespace Erdos478.BinomialReadout
open Finset ThinnedImages
open scoped Classical

def uniformGood (T k m : ℕ) (s : ℝ) (J : Finset ℕ) : Prop :=
  ∀ z∈queries T,
    |estimate s k (residue z) (J∩indices z)-((indices z).image (residue z)).card|<(indices z).card*tolerance m ∧
    ((J∩indices z).card:ℝ)<2*(indices z).card*s

theorem common_risk {m k T : ℕ} (pos : 0<m) (fit : 2*m≤k) {s : ℝ} (floorRate : rate k m≤s) (sh : s≤1/2) (large : threshold k≤T) :
    chance (Ico 1 (T^4+1)) s (fun J ↦ ¬uniformGood T k m s J)≤risk T := by
  have sub (z) (hz : z∈queries T) : indices z⊆Ico 1 (T^4+1) := by
    obtain ⟨_,_,hl,hu,_⟩ := mem_filter.mp hz
    exact Ico_subset_Ico hl hu
  have long (z) (hz : z∈queries T) : T^2≤(indices z).card := by
    simpa only [indices,Nat.card_Ico,Nat.add_sub_cancel_left] using (mem_filter.mp hz).2.2.2.2
  have sp := (rate_range pos fit).1.trans_le floorRate
  have su : s≤1 := by linarith
  have bound := family_failure _ _ indices residue pos fit floorRate sh large sub long
  apply (chance_mono _ sp.le su ?_).trans (bound.trans ?_)
  · intro J _ bad
    simp only [uniformGood,not_forall,not_and_or,not_lt] at bad
    obtain ⟨z,hz,v⟩ := bad
    exact ⟨z,hz,v⟩
  · unfold risk
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast query_card T

theorem common_indices {m k T : ℕ} (pos : 0<m) (fit : 2*m≤k) {s : ℝ} (floorRate : rate k m≤s) (sh : s≤1/2) (large : threshold k≤T) (small : risk T<1) :
    ∃ J⊆Ico 1 (T^4+1),uniformGood T k m s J := by
  obtain ⟨J,h,good⟩ := exists_outside _ _ _ ((common_risk pos fit floorRate sh large).trans_lt small)
  exact ⟨J,h,Classical.not_not.mp good⟩

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.uniformGood
#print axioms Erdos478.BinomialReadout.common_risk
#print axioms Erdos478.BinomialReadout.common_indices
