import ThetaHardyQuarterLabels
import ThetaHardyMesoscopicCounts

/-! Comparing the signed primitive labels to the signs of the original integer rows. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardySignedTailCounts
open ThetaHardyQuarterLabels ThetaHardyWedgeCounts ThetaHardyExtremeCutoff ThetaExtremeHardyLabels
open ThetaPrimitiveHardyInjection ThetaHardyPowerPeriods ThetaHardyThresholdSandwich
open ThetaCotangentTriangle
open ThetaDiagonal (sign rep)
open ThetaRationalRows (row)
open ThetaSignedRowRemainder

def aboveSign (p : ℕ) (y : ℝ) (neg : Bool) := (evenRows p).filter fun h => y< signValue neg*(S' h p:ℝ)

lemma signed {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hHp : H<p)
    {u b : ℕ} (hz : (u,b)∈labels H) : (sign (slope p u b):ℝ)=polarity p (u,b) := by
  rw [value (Fact.out : p.Prime) hHp hz]
  obtain ⟨hu,hb,ou,ob,hc,_⟩ := spec.mp hz
  have hup := hu.2.trans_lt hHp
  have hbp := hb.2.trans_lt hHp
  have he : sign (slope p u b)=quotientSign p b u := by
    have hcoe : (slope p u b : ZMod p)=(u : ZMod p)/b := by
      unfold ThetaExtremeHardyLabels.slope
      rw [Units.val_div_eq_div_val,unit_coe hu.1 hup,unit_coe hb.1 hbp]
    unfold ThetaDiagonal.sign rep quotientSign
    rw [hcoe]
  rw [he]
  unfold rowSign
  by_cases h : b=1
  · subst b;simp [quotientSign,ZMod.val_natCast_of_lt hup,ou]
  · have dv : ¬b∣u := by intro w;have := Nat.gcd_eq_right w;omega
    rw [quotient_eq_reciprocal_of_not_dvd hp ob ou dv hbp hup,if_neg h]

theorem selected_set {p L : ℕ} [Fact p.Prime] (hp : p%2=1) (hL : L≤p.sqrt)
    {y : ℝ} (hy : y+cost p < (p:ℝ)/L) (neg : Bool) (A : Finset (ℕ × ℕ))
    (hA : ∀ z∈A,z∈labels L ∧ polarity p z=signValue neg) :
    A.image (rowIndex p) ⊆ aboveSign p y neg := by
  rintro i hi
  obtain ⟨⟨u,b⟩,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨mem,hs⟩ := hA _ hz
  have hHp := hL.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  have sig := (signed hp hHp mem).trans hs
  obtain ⟨hu,hb,ou,ob,hc,prod⟩ := spec.mp mem
  have e := uniform hp hu.1 (hu.2.trans hL) hb.1 (hb.2.trans hL) hc
  rw [if_pos ⟨ou,ob⟩] at e
  have hm : (p:ℝ)/L≤(p:ℝ)/(u*b:ℕ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.mul_pos hu.1 hb.1) (by exact_mod_cast prod)
  apply mem_filter.mpr ⟨source_mem hp _,?_⟩
  rw [source_value hp,Int.cast_mul,sig]
  have sq : signValue neg*signValue neg=1 := by cases neg <;> norm_num [signValue]
  rw [←mul_assoc,sq,one_mul]
  linarith only [hy,hm,(abs_le.mp e).1]

theorem selected {p L : ℕ} [Fact p.Prime] (hp : p%2=1) (hL : L≤p.sqrt)
    {y : ℝ} (hy : y+cost p < (p:ℝ)/L) (neg : Bool) :
    (chosen p L neg).image (rowIndex p) ⊆ aboveSign p y neg := by
  apply selected_set hp hL hy
  intro z hz
  exact ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩

theorem lower {p L : ℕ} [Fact p.Prime] (hp : p%2=1) (hL : L≤p.sqrt)
    (hcap : 2*L^2<p) {y : ℝ} (hy : y+cost p < (p:ℝ)/L) (neg : Bool) :
    ((labels L).card:ℝ)-10*L≤4*(aboveSign p y neg).card := by
  have hHp := hL.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  have inj := (injective_of_small hHp hcap).mono (show (↑(chosen p L neg):Set (ℕ × ℕ))⊆labels L from
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
  have c := card_le_card (selected hp hL hy neg)
  rw [card_image_of_injOn inj] at c
  exact (ThetaHardyQuarterLabels.lower (Fact.out : p.Prime) hHp neg).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast c) (by norm_num))

lemma split (p : ℕ) {y : ℝ} (h : 0≤y) (neg : Bool) :
    (aboveSign p y neg).card+(aboveSign p y (!neg)).card=(above p y).card := by
  cases neg <;> simp only [Bool.not_false,Bool.not_true,aboveSign,above,signValue,if_true,if_false,Bool.false_eq_true,
    one_mul,neg_one_mul]
  all_goals
    rw [←card_union_of_disjoint (by
      apply Finset.disjoint_left.mpr
      intro j h1 h2
      have a := (mem_filter.mp h1).2
      have b := (mem_filter.mp h2).2
      linarith)]
    congr 1
    ext j
    simp only [mem_union,mem_filter,lt_abs]
    tauto

#print axioms selected
#print axioms lower
#print axioms split
end Arxiv.«2501.03234».ThetaHardySignedTailCounts
