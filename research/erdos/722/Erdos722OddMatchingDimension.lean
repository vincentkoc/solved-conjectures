import Erdos722OddPairSlots

/-! In the odd boundary case a new disjoint block pair meeting the exposed vertices loses a full power of the group order, unless both blocks are contained. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv
open scoped Classical
noncomputable section

def matchingDimension (k a b : ℕ) : ℕ :=
  max (if a+b≤k then k+1-(a+b) else 0) (k-max a b)

theorem dimension_balance {r a b : ℕ} (ha : a≤2*r+1) (hb : b≤2*r+1) :
    matchingDimension (2*r+1) a b+(r-a)+(r-b)≤2*(2*r+1)-a-b := by
  unfold matchingDimension
  split <;> omega

theorem dimension_touched {r a b : ℕ} (hr : 0<r) (ha : a≤2*r+1) (hb : b≤2*r+1)
    (touch : 0<a+b) (other : a<2*r+1 ∨ b<2*r+1) :
    matchingDimension (2*r+1) a b+(r-a)+(r-b)+1≤2*(2*r+1)-a-b := by
  unfold matchingDimension
  split <;> omega

variable {G : Type*} [DecidableEq G]

theorem double_pin_bound {U A B : Finset G} (e : ↥A ≃ ↥B) :
    (doublePins U e).card≤min (A∩U).card (B∩U).card := by
  classical
  apply le_min
  · let enc (x : ↥(doublePins U e)) : ↥(A∩U) :=
      ⟨x.val.val,mem_inter.mpr ⟨x.val.property,(mem_filter.mp x.property).2.1⟩⟩
    have inj : Function.Injective enc := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(A∩U) => z.val) h))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc inj
  · let enc (x : ↥(doublePins U e)) : ↥(B∩U) :=
      ⟨(e x.val).val,mem_inter.mpr ⟨(e x.val).property,(mem_filter.mp x.property).2.2⟩⟩
    have inj : Function.Injective enc := fun _ _ h =>
      Subtype.ext (e.injective (Subtype.ext (congrArg (fun z : ↥(B∩U) => z.val) h)))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc inj

theorem free_dimension {U A B : Finset G} (e : ↥A ≃ ↥B) :
    (freeHeads U e).card≤matchingDimension A.card (A∩U).card (B∩U).card := by
  have eq := free_and_pinned_card (U:=U) e
  have bound := double_pin_bound (U:=U) e
  exact le_trans (by omega : (freeHeads U e).card≤A.card-max (A∩U).card (B∩U).card) (le_max_right ..)

theorem free_shift_dimension {U A B : Finset G} (e : ↥A ≃ ↥B) (none : (doublePins U e).card=0) :
    (freeHeads U e).card+1≤matchingDimension A.card (A∩U).card (B∩U).card := by
  have eq := free_and_pinned_card (U:=U) e
  have fits : (A∩U).card+(B∩U).card≤A.card := by omega
  rw [matchingDimension,if_pos fits]
  exact le_trans (by omega) (le_max_left ..)

variable [Group G] [Fintype G]

theorem matching_dimension_bound {U A B : Finset G} (e : ↥A ≃ ↥B) (V : Finset (Perm G))
    (agree : ∀ g∈V,∀ h∈V,∀ x∈U,g x=h x)
    (hit : ∀ g∈V,∃ a : G,∀ x : ↥A,g (e x).val=g x.val*a) :
    V.card≤(Fintype.card G)^(matchingDimension A.card (A∩U).card (B∩U).card)*
      (Fintype.card G-(U∪A∪B).card).factorial := by
  classical
  by_cases pins : (doublePins U e).Nonempty
  · obtain ⟨x,hx⟩ := pins
    exact (determined_shift_bound e ⟨x,(mem_filter.mp hx).2⟩ V agree hit).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos (free_dimension e)))
  · have none : (doublePins U e).card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pins)
    have bound := arbitrary_shift_bound e V agree hit
    rw [←Nat.mul_assoc,←Nat.pow_succ'] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos (free_shift_dimension e none)))

#print axioms matchingDimension
#print axioms dimension_balance
#print axioms dimension_touched
#print axioms double_pin_bound
#print axioms free_dimension
#print axioms free_shift_dimension
#print axioms matching_dimension_bound
end
end Erdos722.OddRegularPoisson
