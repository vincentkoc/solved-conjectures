import Erdos478CanonicalEndValues

/-! # Image loss and pairs of equal factorial values at the ends -/
namespace Erdos478.EndWindows
open Finset
open scoped Classical
noncomputable section

/-- Each non-unique point occurs as the first coordinate of an ordered collision. -/
theorem finite_image_loss {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    S.card-(S.image f).card ≤ ((S ×ˢ S).filter fun z => z.1≠z.2 ∧ f z.1=f z.2).card := by
  let C := (S ×ˢ S).filter fun z => z.1≠z.2 ∧ f z.1=f z.2
  let A := C.image Prod.fst
  have sub : A⊆S := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have inj : Set.InjOn f (↑(S \ A) : Set α) := by
    intro x hx y hy e
    by_contra ne
    have cm : (x,y)∈C := mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩,ne,e⟩
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y),cm,rfl⟩)
  have le : (S \ A).card≤(S.image f).card := by
    rw [←card_image_of_injOn inj]
    exact card_le_card (image_subset_image sdiff_subset)
  have cap : A.card≤C.card := card_image_le
  have ac := card_le_card sub
  rw [card_sdiff_of_subset sub] at le
  change S.card-(S.image f).card≤C.card
  omega

def pairs (H : ℕ) := ((marks H) ×ˢ (marks H)).filter fun z => z.1≠z.2
def hits (p H : ℕ) := (pairs H).filter fun z => p∣(det z.1 z.2).natAbs

theorem loss_le_hits {p H : ℕ} [Fact p.Prime] (hH : 0<H) (hp : H+1<p) :
    2*H-(endValues p H).card≤(hits p H).card := by
  rw [endValues_card hH hp,←marks_card]
  apply (finite_image_loss (marks H) (value p)).trans
  apply card_le_card
  intro z hz
  obtain ⟨pair,ne,eq⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp pair
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨pair,ne⟩,det_dvd
    ((mem_marks.mp hx).trans_lt (show H<p by omega))
    ((mem_marks.mp hy).trans_lt (show H<p by omega)) eq⟩

#print axioms finite_image_loss
#print axioms loss_le_hits
end
end Erdos478.EndWindows
