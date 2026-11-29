import ThetaHardyThinPairs

/-! Refine the coarse square-root window by deleting pairs with a small coordinate. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyTrimmedWindow
open ThetaHardyThinPairs ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection
open ThetaExtremeHardyLabels ThetaHardyThresholdSandwich
open ThetaRationalRows (row)

theorem inside {p L K : ℕ} [Fact p.Prime] (hp : p%2=1) (k : 0<K) (l : L<p) {y : ℝ}
    (gap : y+allowance L K<(p:ℝ)/L) : ((labels L) \ thin L K).image (rowIndex p) ⊆ above p y := by
  rintro _ hi
  obtain ⟨⟨u,b⟩,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨z,t⟩ := mem_sdiff.mp hz
  obtain ⟨hu,hb,_,_,_,prod⟩ := spec.mp z
  have q := approximate hp l k z t
  have r := div_le_div_of_nonneg_left (Nat.cast_nonneg p)
    (show (0:ℝ)<(u*b:ℕ) by exact_mod_cast Nat.mul_pos hu.1 hb.1) (show (u*b:ℕ)≤(L:ℝ) by exact_mod_cast prod)
  apply mem_filter.mpr ⟨source_mem hp _,?_⟩
  rw [abs_value hp]
  linarith only [gap,r,(abs_le.mp q).1,le_abs_self (row (slope p u b):ℝ)]

theorem outside {p B U K : ℕ} [Fact p.Prime] (hp : p%2=1) (k : 0<K) (bnd : B<p) {y : ℝ}
    (coarse : cost p+(p:ℝ)/(B+1:ℕ)≤y) (fine : allowance B K+(p:ℝ)/(U+1:ℕ)≤y) :
    above p y ⊆ (labels U).image (rowIndex p) ∪ (thin B K).image (rowIndex p) := by
  intro i hi
  obtain ⟨⟨u,b⟩,z,rfl⟩ := mem_image.mp (outer hp coarse hi)
  by_cases t : (u,b)∈thin B K
  · exact mem_union_right _ (mem_image_of_mem _ t)
  obtain ⟨hu,hb,ou,ob,c,old⟩ := spec.mp z
  have bound : u*b≤U := by
    by_contra! H
    have a := approximate hp bnd k z t
    have f := abs_sub_abs_le_abs_sub (row (slope p u b):ℝ) ((p:ℝ)/(u*b:ℕ))
    rw [abs_of_nonneg (by positivity : 0≤(p:ℝ)/(u*b:ℕ))] at f
    have high := (mem_filter.mp hi).2
    rw [abs_value hp] at high
    have r := div_le_div_of_nonneg_left (Nat.cast_nonneg p) (show 0<((U+1:ℕ):ℝ) by positivity)
      (show ((U+1:ℕ):ℝ)≤(u*b:ℕ) by exact_mod_cast H)
    linarith only [high,f,a,fine,r]
  exact mem_union_left _ (mem_image_of_mem _ (spec.mpr ⟨⟨hu.1,(Nat.le_mul_of_pos_right _ hb.1).trans bound⟩,
    ⟨hb.1,(Nat.le_mul_of_pos_left _ hu.1).trans bound⟩,ou,ob,c,bound⟩))

theorem counts {p L U B K : ℕ} [Fact p.Prime] (hp : p%2=1) (k : 0<K) (b : B<p)
    (l : L<p) (inj : 2*L^2<p) {y : ℝ} (low : y+allowance L K<(p:ℝ)/L)
    (coarse : cost p+(p:ℝ)/(B+1:ℕ)≤y) (fine : allowance B K+(p:ℝ)/(U+1:ℕ)≤y) :
    (labels L).card ≤ (above p y).card+2*L*K ∧ (above p y).card ≤ (labels U).card+2*B*K := by
  have sub := filter_subset (fun z : ℕ × ℕ => z.1≤K ∨ z.2≤K) (labels L)
  have c := card_le_card (inside hp k l low)
  rw [card_image_of_injOn ((injective_of_small l inj).mono (by intro z h;exact (mem_sdiff.mp h).1))] at c
  have e : ((labels L) \ thin L K).card+(thin L K).card=(labels L).card := card_sdiff_add_card_eq_card sub
  refine ⟨e ▸ Nat.add_le_add c (size L K),?_⟩
  exact (card_le_card (outside hp k b coarse fine)).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le (card_image_le.trans (size B K))))

#print axioms inside
#print axioms outside
#print axioms counts
end Arxiv.«2501.03234».ThetaHardyTrimmedWindow
