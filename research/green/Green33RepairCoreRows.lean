import Green33WeightedPairCharges
import Green33WeightedRepairCertificate

/-! Unit-radix short sites already cover a baseline of quotient residues.
The complementary residues must be paid for by wider pairs. -/
open Finset
open scoped Pointwise
namespace Green33WeightedFrontier
open Green33ApproximateCovers
variable {M : ℕ+}

def unitSites (L : Finset (ZMod M)) (d : ZMod M → ℕ) := L.filter (fun u => d u=1)
def highSites (L : Finset (ZMod M)) (d : ZMod M → ℕ) := L.filter (fun u => d u≠1)

def coreRows (A L : Finset (ZMod M)) (d : ZMod M → ℕ) :=
  strictSums A ∪ (A+unitSites L d)

noncomputable def certificateCost (A L : Finset (ZMod M)) (b d : ZMod M → ℕ) : ℝ :=
  (∑ a∈A,(b a:ℝ)) + charge L d

theorem split_cost (A L : Finset (ZMod M)) (b d : ZMod M → ℕ) :
    certificateCost A L b d = (A.card:ℝ)+(unitSites L d).card+
      (expansion A b+charge (highSites L d) d) := by
  have ones : charge (unitSites L d) d=(unitSites L d).card := by
    unfold charge
    rw [show ((unitSites L d).card:ℝ)=∑ _∈unitSites L d,(1:ℝ) by simp]
    apply sum_congr rfl
    intro u hu
    rw [(mem_filter.mp hu).2]
    norm_num
  have split : charge (unitSites L d) d+charge (highSites L d) d=charge L d :=
    sum_filter_add_sum_filter_not ..
  have wide : expansion A b=(∑ a∈A,(b a:ℝ))-(A.card:ℝ) := by
    simp [expansion,sum_sub_distrib]
  unfold certificateCost
  linarith

theorem core_capacity (A L : Finset (ZMod M)) (d : ZMod M → ℕ) (ha : A.Nonempty) :
    2*(coreRows A L d).card < (A.card+(unitSites L d).card)^2 := by
  have s : (strictSums A).card ≤ A.card.choose 2 := card_image_le.trans_eq (card_powersetCard ..)
  have m : (A+unitSites L d).card ≤ A.card*(unitSites L d).card := card_image₂_le ..
  have join := card_union_le (strictSums A) (A+unitSites L d)
  change (coreRows A L d).card ≤ _ at join
  rw [Nat.choose_two_right] at s
  have t : 2*(strictSums A).card ≤ A.card*(A.card-1) := by omega
  have positive := card_pos.mpr ha
  have sub : A.card-1+1=A.card := by omega
  nlinarith only [t,m,join,positive,congrArg (fun v : ℕ => A.card*v) sub,
    Nat.zero_le ((unitSites L d).card^2)]

theorem residual_pair_count (A L : Finset (ZMod M)) (b d : ZMod M → ℕ)
    (cover : ∀ z∉strictSums A, ∃ a∈A, ∃ u∈L, a+u=z ∧ d u≤b a) :
    (coreRows A L d)ᶜ.card ≤ (widePairs A (highSites L d) b d).card := by
  classical
  apply card_le_card_of_surjOn (fun p : ZMod M × ZMod M => p.1+p.2)
  intro z hz
  have no := mem_compl.mp hz
  obtain ⟨a,ha,u,hu,eq,eligible⟩ := cover z (fun h => no (mem_union_left _ h))
  have heavy : d u≠1 := by
    intro du
    exact no (mem_union_right _ (mem_add.mpr ⟨a,ha,u,mem_filter.mpr ⟨hu,du⟩,eq⟩))
  exact ⟨(a,u),mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_filter.mpr ⟨hu,heavy⟩⟩,eligible⟩,eq⟩

#print axioms split_cost
#print axioms core_capacity
#print axioms residual_pair_count
end Green33WeightedFrontier
