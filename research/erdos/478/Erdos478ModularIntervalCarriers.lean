import Erdos478SmallDoublingSurvival

/-! A translated interval of at most p indices lies in a modular carrier of
the same size and additive doubling at most two, including after wraparound. -/
namespace Erdos478.DoublingErasures
open Finset
open scoped Pointwise
noncomputable section

def segment (a H : ℕ) := (range H).image (fun j => a+j)

def modularSegment (p a H : ℕ) : Finset (ZMod p) := (range H).image (fun j : ℕ => (a:ZMod p)+j)

theorem modular_segment_card {p a H : ℕ} (cap : H≤p) : (modularSegment p a H).card=H := by
  have inj : Set.InjOn (fun j : ℕ => (a:ZMod p)+j) (range H) := by
    intro i hi j hj eq
    have same := congrArg ZMod.val (add_left_cancel eq)
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le cap),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le cap)] at same
  exact (card_image_of_injOn inj).trans (card_range H)

theorem modular_segment_doubling (p a H : ℕ) (cap : H≤p) :
    (modularSegment p a H+modularSegment p a H).card≤2*(modularSegment p a H).card := by
  rw [modular_segment_card cap]
  have sub : modularSegment p a H+modularSegment p a H⊆modularSegment p (a+a) (2*H) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨i+j,mem_range.mpr (by have := mem_range.mp hi;have := mem_range.mp hj;omega),?_⟩
    push_cast
    ring
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

#print axioms modular_segment_card
#print axioms modular_segment_doubling
end
end Erdos478.DoublingErasures
