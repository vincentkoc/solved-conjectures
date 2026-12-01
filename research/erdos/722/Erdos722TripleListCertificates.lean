import Mathlib.Tactic

/-! Double-count partial point agreements of arbitrary maps. Summing
binomial moments over full codewords gives a list bound even when the
received word repeats target values. -/
namespace Erdos722.CircleInterpolation
open Finset
open scoped Classical
variable {V W U : Type*} [DecidableEq W]

noncomputable def agreements (A : Finset V) (u w : V → W) := A.filter (fun x ↦ u x=w x)

theorem subagreement (A : Finset V) (u w : V → W) (k : ℕ) :
    (agreements A u w).powersetCard k=(A.powersetCard k).filter (fun X ↦ ∀ x∈X,u x=w x) := by
  classical
  ext X
  simp only [mem_powersetCard,mem_filter]
  constructor
  · rintro ⟨sub,sz⟩
    exact ⟨⟨sub.trans (filter_subset ..),sz⟩,fun x hx ↦ (mem_filter.mp (sub hx)).2⟩
  · rintro ⟨⟨sub,sz⟩,match'⟩
    exact ⟨fun x hx ↦ mem_filter.mpr ⟨sub hx,match' x hx⟩,sz⟩

theorem agreement_moment (C : Finset U) (maps : U → V → W) (A : Finset V) (w : V → W) (k : ℕ) :
    (∑ u∈C,(agreements A (maps u) w).card.choose k)=
      ∑ X∈A.powersetCard k,(C.filter (fun u ↦ ∀ x∈X,maps u x=w x)).card := by
  classical
  simp only [←card_powersetCard,subagreement,card_filter]
  exact sum_comm

theorem agreement_list_bound (C : Finset U) (maps : U → V → W) (A : Finset V) (w : V → W) (k t : ℕ) :
    (C.filter (fun u ↦ t≤(agreements A (maps u) w).card)).card*t.choose k≤
      ∑ X∈A.powersetCard k,(C.filter (fun u ↦ ∀ x∈X,maps u x=w x)).card := by
  classical
  let good := C.filter (fun u ↦ t≤(agreements A (maps u) w).card)
  rw [←agreement_moment]
  calc
    _ = ∑ _u∈good,t.choose k := by simp [good]
    _ ≤ ∑ u∈good,(agreements A (maps u) w).card.choose k :=
      sum_le_sum fun u hu ↦ Nat.choose_le_choose k (mem_filter.mp hu).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.agreements
#print axioms Erdos722.CircleInterpolation.subagreement
#print axioms Erdos722.CircleInterpolation.agreement_moment
#print axioms Erdos722.CircleInterpolation.agreement_list_bound
