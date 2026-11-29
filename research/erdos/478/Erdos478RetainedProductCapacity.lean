import Erdos478SignedRetainedEdges
import Erdos478ErasedTransitions

/-! # Mixed-product capacity after deleting adjacent factorial transitions -/
namespace Erdos478.RetainedFactorials
open Finset SignedProducts ParityProducts
open Arxiv.«2501.03234» ThetaFourier ThetaOddInverseCount ThetaReciprocalCutoff
variable {p : ℕ} [Fact p.Prime]

def witness (x : ZMod p) := if x.val%2=0 then x else x⁻¹

theorem witness_count (hp : p%2=1) :
    p/2+inverseCount p ≤ ((univ.erase (0:ZMod p)).image witness).card := by
  let V := (odds p).image Neg.neg
  let J := (odds p).filter fun x => x⁻¹∈odds p
  have parity {x : ZMod p} (hx : x∈odds p) : x.val%2=1 := (mem_filter.mp hx).2
  have even {x : ZMod p} (hx : x∈V) : x≠0 ∧ x.val%2=0 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have h := parity hy
    have nz : y≠0 := by rintro rfl;simp at h
    let : NeZero y := ⟨nz⟩
    have lt := y.val_lt
    exact ⟨neg_ne_zero.mpr nz,by rw [ZMod.val_neg_of_ne_zero];omega⟩
  have ds : Disjoint V J := by
    apply disjoint_left.mpr
    intro x h j
    have := (even h).2
    have := parity (mem_filter.mp j).1
    omega
  have inc : V∪J ⊆ (univ.erase (0:ZMod p)).image witness := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨(even h).1,mem_univ _⟩,by simp [witness,(even h).2]⟩
    · have odd := parity (mem_filter.mp h).2
      have nz : x⁻¹≠0 := by intro eq;rw [eq] at odd;simp at odd
      exact mem_image.mpr ⟨x⁻¹,mem_erase.mpr ⟨nz,mem_univ _⟩,by simp [witness,odd]⟩
  have eq : V.card=p/2 := (card_image_of_injective _ neg_injective).trans (card_odds hp)
  have b := card_le_card inc
  rwa [card_union_of_disjoint ds,eq] at b

theorem mixed_after_loss {J : Finset ℕ} (hp : p%2=1) (dom : J⊆range p) (closed : Closed p J) :
    p/2+inverseCount p ≤ (mixed p J).card+(lost p J).card := by
  have inc : (univ.erase (0:ZMod p)).image witness ⊆ mixed p J ∪ (lost p J).image witness := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases h : x∈Edges p J
    · apply mem_union_left
      rcases (show x.val%2=0 ∨ x.val%2=1 by omega) with e|e
      · simpa [witness,e] using (edge_mixed hp dom closed h).1 e
      · simpa [witness,e] using (edge_mixed hp dom closed h).2 e
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,h⟩,rfl⟩)
  exact (witness_count hp).trans ((card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)))

theorem signed_after_loss {J : Finset ℕ} (hp : p%2=1) (dom : J⊆range p) (closed : Closed p J) :
    p-1 ≤ (signs (mixed p J)).card+(lost p J).card := by
  have inc : univ.erase (0:ZMod p) ⊆ signs (mixed p J) ∪ lost p J := by
    intro x hx
    by_cases h : x∈Edges p J
    · exact mem_union_left _ (edge_signed hp dom closed h).1
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  simpa only [card_erase_of_mem (mem_univ (0:ZMod p)),card_univ,ZMod.card] using (card_le_card inc).trans (card_union_le ..)

theorem retained_discrepancy {J : Finset ℕ} (hp : p%2=1) (dom : J⊆range p) (closed : Closed p J) :
    25*(p:ℝ) ≤ 12*((image p J).card:ℝ)^2+85+10*discrepancy p+30*(lost p J).card := by
  have lo : ((p/2:ℕ):ℝ)+inverseCount p ≤ ((mixed p J).card:ℝ)+(lost p J).card := by
    exact_mod_cast mixed_after_loss hp dom closed
  have div : 2*((p/2:ℕ):ℝ)+1=p := by exact_mod_cast (show 2*(p/2)+1=p by omega)
  have inv := (abs_le.mp (inverse_discrepancy hp)).1
  have hpos := (Fact.out : p.Prime).two_le
  have signed : (p:ℝ)-1 ≤ ((signs (mixed p J)).card:ℝ)+(lost p J).card := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1≤p)]
    exact_mod_cast signed_after_loss hp dom closed
  have cap := (reflected hp dom closed).joint_bound (free hp dom)
  rw [image_union] at cap
  change 5*(2*(mixed p J).card+(signs (mixed p J)).card) ≤ 6*(image p J).card^2+30 at cap
  have cr : 5*(2*((mixed p J).card:ℝ)+((signs (mixed p J)).card:ℝ)) ≤ 6*((image p J).card:ℝ)^2+30 := by exact_mod_cast cap
  linarith only [lo,div,inv,signed,cr]

#print axioms witness_count
#print axioms mixed_after_loss
#print axioms signed_after_loss
#print axioms retained_discrepancy
end Erdos478.RetainedFactorials
