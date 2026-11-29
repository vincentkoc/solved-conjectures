import Erdos478CanonicalEndValues

/-! # Index counts and sharpness of the two-ended factorial cutoff -/
namespace Erdos478.EndWindows
open Finset

theorem end_subset_host {p H : ℕ} (hp : H+1<p) :
    endValues p H ⊆ (Ico 1 p).image (fun i => i.factorial%p) := by
  apply image_subset_image
  intro i hi
  rcases mem_union.mp hi with h|h <;> obtain ⟨lo,up⟩ := mem_Icc.mp h <;>
    exact mem_Ico.mpr ⟨by omega,by omega⟩

theorem indices_card {p H : ℕ} (hp : 2*H+1<p) : (indices p H).card=2*H+1 := by
  have dis : Disjoint (Icc 1 H) (Icc (p-1-H) (p-1)) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨_,u⟩ := mem_Icc.mp hi
    obtain ⟨l,_⟩ := mem_Icc.mp hj
    omega
  rw [indices,card_union_of_disjoint dis,Nat.card_Icc,Nat.card_Icc]
  omega

theorem excess_and_forced {p H : ℕ} [Fact p.Prime] (hh : 0<H) (hp : 2*H+1<p) :
    (indices p H).card-(endValues p H).card=1+(2*H-(endValues p H).card) := by
  have bound : (endValues p H).card≤2*H := by
    rw [endValues_card hh (by omega),←marks_card]
    exact card_image_le
  rw [indices_card hp]
  omega

theorem forced_pair {p : ℕ} [Fact p.Prime] (hp : 2<p) :
    (p-2).factorial%p=(1:ℕ).factorial%p := by
  have w := ParityProducts.reflected_factorials (p:=p) 1 (by omega)
  have z : ((p-2).factorial : ZMod p)=((1:ℕ).factorial:ZMod p) := by
    simpa [show p-1-1=p-2 by omega] using w
  simpa only [ZMod.val_natCast] using congrArg ZMod.val z

set_option maxRecDepth 4096 in
/-- The strict cutoff cannot be weakened to a non-strict one, even with disjoint ends. -/
theorem sharp_example : Nat.Prime 577 ∧ (4:ℕ).factorial^2+1=577 ∧
    (4:ℕ).factorial%577=(572:ℕ).factorial%577 ∧ (endValues 577 4).card=7 := by
  decide +kernel

#print axioms end_subset_host
#print axioms indices_card
#print axioms excess_and_forced
#print axioms forced_pair
#print axioms sharp_example
end Erdos478.EndWindows
