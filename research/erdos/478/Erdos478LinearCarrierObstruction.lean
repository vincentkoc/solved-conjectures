import Erdos478ModularIntervalCarriers

/-! A linear-scale obstruction comes from tiling the entire first
factorial half by consecutive intervals, each of doubling at most two. -/
namespace Erdos478.DoublingErasures
open Finset
open scoped Classical Pointwise
noncomputable section

theorem full_erasure_by_intervals {p b H : ℕ} (pos : 0<H) (cap : H≤p) (tiles : p/2-1≤b*H) :
    ∃ W : Finset (Finset ℕ),W.card≤b ∧ (∀ w∈W,∃ C : Finset (ZMod p),C.card=H ∧
      (C+C).card≤2*C.card ∧ ∀ x∈w,(x:ZMod p)∈C) ∧ Ico 1 (p/2)⊆W.biUnion id := by
  let W := (range b).image (fun j => segment (1+j*H) H)
  have count : W.card≤b := card_image_le.trans_eq (card_range b)
  refine ⟨W,count,?_,?_⟩
  · intro w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    refine ⟨modularSegment p (1+j*H) H,modular_segment_card cap,modular_segment_doubling _ _ _ cap,?_⟩
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨r,hr,(Nat.cast_add _ _).symm⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    let j := (x-1)/H
    let r := (x-1)%H
    have jr : j<b := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have rr : r<H := Nat.mod_lt _ pos
    have cuts : r+H*j=x-1 := Nat.mod_add_div _ _
    refine mem_biUnion.mpr ⟨segment (1+j*H) H,mem_image.mpr ⟨j,mem_range.mpr jr,rfl⟩,?_⟩
    change x∈(range H).image (fun t => 1+j*H+t)
    exact mem_image.mpr ⟨r,mem_range.mpr rr,by rw [Nat.mul_comm j H];omega⟩

theorem necessary_interval_budget {p K m b D H : ℕ} (two : 2≤K) (pos : 0<H) (cap : H≤p)
    (size : H^(m+1)≤p^m) (need : 0<D) (good : Survival K m b D p) : b*H<p/2-1 := by
  by_contra! tiles
  obtain ⟨W,count,sets,cover⟩ := full_erasure_by_intervals pos cap tiles
  have carriers : ∀ w∈W,HasCarrier p K m w := by
    intro w hw
    obtain ⟨C,eq,dbl,inc⟩ := sets w hw
    exact ⟨C,dbl.trans (Nat.mul_le_mul_right _ two),eq.symm ▸ size,inc⟩
  have deficit := good _ (mem_insert_self ..) W count carriers
  dsimp only at deficit
  rw [sdiff_eq_empty_iff_subset.mpr cover,image_empty,card_empty] at deficit
  omega

theorem stage_growth_ceiling {p L : ℕ} (pp : 0<p) (two : 2≤L)
    (good : Survival L L L L p) : L^(L+1)<p := by
  by_contra! high
  have one := necessary_interval_budget (H:=1) two (by decide) pp (by rw [one_pow];have h : 0<p^L := Nat.pow_pos pp;omega) (by omega) good
  rw [Nat.mul_one] at one
  let H := p/L
  have pos : 0<H := Nat.div_pos (by omega) (by omega)
  have len : H*L≤p := Nat.div_mul_le_self ..
  have power : H^(L+1)≤p^L := by
    refine Nat.le_of_mul_le_mul_right (c:=L^(L+1)) ?_ (by positivity)
    calc
      _=(H*L)^(L+1) := (mul_pow ..).symm
      _≤p^(L+1) := Nat.pow_le_pow_left len _
      _≤p^L*L^(L+1) := by rw [pow_succ];exact Nat.mul_le_mul_left _ high
  have impossible := necessary_interval_budget two pos (Nat.div_le_self ..) power (by omega) good
  have rem := Nat.mod_lt p (by omega : 0<L)
  have eq := Nat.mod_add_div p L
  change L*H<p/2-1 at impossible
  dsimp [H] at impossible
  omega

#print axioms full_erasure_by_intervals
#print axioms necessary_interval_budget
#print axioms stage_growth_ceiling
end
end Erdos478.DoublingErasures
