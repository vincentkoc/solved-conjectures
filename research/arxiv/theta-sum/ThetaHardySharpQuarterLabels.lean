import ThetaHardyQuarterTails
import ThetaExtremeHardyProgressions

/-! In the two regular prime classes the descending and ascending label counts force opposite extremes. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySharpQuarterLabels
open ThetaHardyQuarterLabels ThetaHardyWedgeCounts ThetaHardyExtremeCutoff ThetaExtremeHardyLabels
open ThetaPrimitiveHardyInjection ThetaSignedExtremeSpectrum ThetaHardySignedTailCounts

def strictWedge (H : ℕ) := (labels H).filter fun z => z.1<z.2
def diagonal (H : ℕ) := (labels H).filter fun z => z.1=z.2

lemma diagonal_card (H : ℕ) : (diagonal H).card≤1 := by
  apply card_le_one.mpr
  rintro ⟨a,b⟩ hz ⟨c,d⟩ ht
  obtain ⟨hs,hs1⟩ := mem_filter.mp hz
  obtain ⟨hh,hh1⟩ := mem_filter.mp ht
  change a=b at hs1
  change c=d at hh1
  subst b d
  have hb := (spec.mp hs).2.2.2.2.1
  have hd := (spec.mp hh).2.2.2.2.1
  simp [Nat.Coprime] at hb hd
  simp [hb,hd]

lemma split_count (H : ℕ) : (wedge H).card+(strictWedge H).card=(labels H).card := by
  rw [wedge,strictWedge]
  simpa only [not_le] using (labels H).card_filter_add_card_filter_not (fun z => z.2≤z.1)

lemma lower_count (H : ℕ) : (labels H).card≤2*(strictWedge H).card+1 := by
  have inc : wedge H ⊆ (strictWedge H).image Prod.swap ∪ diagonal H := by
    rintro ⟨a,b⟩ hz
    obtain ⟨mem,le⟩ := mem_filter.mp hz
    rcases lt_or_eq_of_le le with lt|eq
    · exact mem_union_left _ (mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨swap_mem mem,lt⟩,rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,eq.symm⟩)
  have I := (card_le_card inc).trans (card_union_le ..)
  have S : ((strictWedge H).image Prod.swap).card≤(strictWedge H).card := card_image_le
  have D := diagonal_card H
  have E := split_count H
  omega

def abundant (p H : ℕ) (neg : Bool) := chosen p H neg ∪ strictWedge H

lemma disjoint (p H : ℕ) (neg : Bool) : Disjoint (chosen p H neg) (strictWedge H) := by
  apply disjoint_left.mpr
  intro z a b
  exact (not_lt.mpr (mem_filter.mp (mem_filter.mp a).1).2) (mem_filter.mp b).2

theorem size {p H : ℕ} (hp : p.Prime) (hHp : H<p) (neg : Bool) :
    3*((labels H).card:ℝ)-10*H-2 ≤ 4*(abundant p H neg).card := by
  rw [abundant,card_union_of_disjoint (disjoint ..),Nat.cast_add]
  have e := ThetaHardyQuarterLabels.lower hp hHp neg
  have f : ((labels H).card:ℝ)≤2*(strictWedge H).card+1 := by exact_mod_cast lower_count H
  linarith

lemma common {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H)
    (neg : Bool) (hr : regular p H neg) {z : ℕ × ℕ} (hz : z∈abundant p H neg) :
    z∈labels H ∧ polarity p z=signValue neg := by
  rcases mem_union.mp hz with w|w
  · exact ⟨(mem_filter.mp (mem_filter.mp w).1).1,(mem_filter.mp w).2⟩
  obtain ⟨u,b⟩ := z
  obtain ⟨hz,hle⟩ := mem_filter.mp w
  obtain ⟨hu,hb,ou,ob,_,_⟩ := spec.mp hz
  change u<b at hle
  have hbn : b≠1 := by omega
  have cls := source_sign hp hH hz neg hr
  have pHp := hH.2.1.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  refine ⟨hz,?_⟩
  rw [←signed hp pHp hz,cls,ThetaExtremeHardyBias.plus_small hle ou]
  cases neg <;> simp [signValue,hbn]

#print axioms lower_count
#print axioms size
#print axioms common
end Arxiv.«2501.03234».ThetaHardySharpQuarterLabels
