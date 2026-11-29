import Erdos478ErasedTransitions

/-! # Reflected edge losses with the positive indices of Erdős 478 -/
namespace Erdos478.RetainedFactorials
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- Include 0! precisely when its positive representative 1! is allowed. -/
def positiveLift (p : ℕ) (J : Finset ℕ) := (range p).filter fun i => max 1 i∈J

omit [Fact p.Prime] in
theorem lift_image (J : Finset ℕ) : image p (positiveLift p J)⊆image p J := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨max 1 i,(mem_filter.mp hi).2,?_⟩
  cases i with
  | zero => rfl
  | succ n => rw [max_eq_right (by omega)]

theorem double_loss (J : Finset ℕ) : (lost p (interior p J)).card ≤ 2*(lost p J).card := by
  let L := lost p J
  have sub : lost p (interior p J) ⊆ L ∪ L.image Neg.neg := by
    intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    have nx := (mem_erase.mp hx).1
    by_contra! out
    have two := not_or.mp (fun h => out (mem_union.mpr h))
    have right : -x∉L := fun h => two.2 (mem_image.mpr ⟨-x,h,neg_neg x⟩)
    have good (y : ZMod p) (nz : y≠0) (ok : y∉L) : y∈Edges p J := by
      by_contra h
      exact ok (mem_sdiff.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,h⟩)
    have front := (mem_filter.mp (good x nx two.1)).2
    have back := (mem_filter.mp (good (-x) (neg_ne_zero.mpr nx) right)).2
    let : NeZero x := ⟨nx⟩
    rw [ZMod.val_neg_of_ne_zero] at back
    have lt := x.val_lt
    have pos := ZMod.val_pos.mpr nx
    apply miss
    exact mem_filter.mpr ⟨mem_univ _,nx,
      mem_filter.mpr ⟨mem_range.mpr lt,front.2.1,(show p-x.val-1=p-1-x.val by omega) ▸ back.2.2⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),front.2.2,(show p-x.val=p-1-(x.val-1) by omega) ▸ back.2.1⟩⟩
  have sz := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  change _ ≤ 2*L.card
  omega

theorem positive_loss (J : Finset ℕ) :
    (lost p (positiveLift p J)).card ≤ 2*(Ico 1 p \ J).card := by
  let M := Ico 1 p \ J
  let cast := fun i : ℕ => (i:ZMod p)
  have inc : lost p (positiveLift p J) ⊆ M.image cast ∪ M.image (fun i => cast (i+1)) := by
    intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    have nz := (mem_erase.mp hx).1
    have lt := x.val_lt
    have pos := ZMod.val_pos.mpr nz
    by_cases h : x.val∈J
    · have has : x.val∈positiveLift p J := mem_filter.mpr ⟨mem_range.mpr lt,by simpa [max_eq_right (show 1≤x.val by omega)] using h⟩
      have m : max 1 (x.val-1)∉J := fun g => miss (mem_filter.mpr ⟨mem_univ _,nz,has,mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩⟩)
      have two : 2≤x.val := by
        by_contra! small
        have e : x.val=1 := by omega
        rw [e] at h m
        exact m h
      rw [max_eq_right (by omega : 1≤x.val-1)] at m
      exact mem_union_right _ (mem_image.mpr ⟨x.val-1,mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,m⟩,
        by simpa only [cast,show x.val-1+1=x.val by omega] using ZMod.natCast_zmod_val x⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨x.val,mem_sdiff.mpr ⟨mem_Ico.mpr ⟨pos,lt⟩,h⟩,ZMod.natCast_zmod_val x⟩)
  have sz := (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  change _ ≤ 2*M.card
  omega

#print axioms double_loss
#print axioms positive_loss
end Erdos478.RetainedFactorials
