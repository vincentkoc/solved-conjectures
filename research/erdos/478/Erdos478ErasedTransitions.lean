import Erdos478RetainedFactorialEdges

/-! # Loss of adjacent transitions under arbitrary deletion of factorial indices -/
namespace Erdos478.RetainedFactorials

open Finset
variable {p : ℕ} [Fact p.Prime]

def interior (p : ℕ) (J : Finset ℕ) := (range p).filter fun i => i∈J ∧ p-1-i∈J

def lost (p : ℕ) [Fact p.Prime] (J : Finset ℕ) := (univ.erase (0:ZMod p)) \ Edges p J

theorem interior_domain (p : ℕ) (J : Finset ℕ) : interior p J⊆range p := filter_subset ..

theorem interior_subset (p : ℕ) (J : Finset ℕ) : interior p J⊆J := fun _ h => (mem_filter.mp h).2.1

theorem interior_closed (p : ℕ) (J : Finset ℕ) : Closed p (interior p J) := by
  intro i hi
  obtain ⟨d,a,b⟩ := mem_filter.mp hi
  have lt := mem_range.mp d
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),b,by simpa only [show p-1-(p-1-i)=i by omega] using a⟩

theorem interior_cost (p : ℕ) (J : Finset ℕ) :
    (range p \ interior p J).card ≤ 2*(range p \ J).card := by
  let M := range p \ J
  have inc : range p \ interior p J ⊆ M ∪ M.image (fun i => p-1-i) := by
    intro i hi
    obtain ⟨d,miss⟩ := mem_sdiff.mp hi
    have lt := mem_range.mp d
    by_cases h : i∈J
    · have mir : p-1-i∉J := fun hm => miss (mem_filter.mpr ⟨d,h,hm⟩)
      exact mem_union_right _ (mem_image.mpr ⟨p-1-i,mem_sdiff.mpr ⟨mem_range.mpr (by omega),mir⟩,by omega⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨d,h⟩)
  have h := (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  change _ ≤ 2*M.card
  omega

theorem lost_cost (J : Finset ℕ) :
    (lost p J).card ≤ 2*(range p \ J).card := by
  let M := range p \ J
  let cast := fun i : ℕ => (i:ZMod p)
  have inc : lost p J ⊆ M.image cast ∪ M.image (fun i => cast (i+1)) := by
    intro x hx
    obtain ⟨nz,miss⟩ := mem_sdiff.mp hx
    have ne := (mem_erase.mp nz).1
    have lt := x.val_lt
    have pos := ZMod.val_pos.mpr ne
    by_cases h : x.val∈J
    · have m : x.val-1∉J := fun a => miss (mem_filter.mpr ⟨mem_univ _,ne,h,a⟩)
      exact mem_union_right _ (mem_image.mpr ⟨x.val-1,mem_sdiff.mpr ⟨mem_range.mpr (by omega),m⟩,
        by simpa only [cast,show x.val-1+1=x.val by omega] using ZMod.natCast_zmod_val x⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨x.val,mem_sdiff.mpr ⟨mem_range.mpr lt,h⟩,ZMod.natCast_zmod_val x⟩)
  have h := (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  change _ ≤ 2*M.card
  omega

theorem lost_interior_cost (J : Finset ℕ) :
    (lost p (interior p J)).card ≤ 4*(range p \ J).card := by
  have a := lost_cost (p:=p) (interior p J)
  have b := interior_cost p J
  omega

#print axioms interior_cost
#print axioms lost_cost
#print axioms lost_interior_cost
end Erdos478.RetainedFactorials
