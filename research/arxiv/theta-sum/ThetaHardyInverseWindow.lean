import ThetaHardyInverseLabels
import ThetaHardyTrimmedWindow

/-! A fine outer hyperbola for the original rows, with both parities allowed in the removed strips. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyInverseWindow
open ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHardyThinPairs
open ThetaExtremeHardyLabels ThetaPrimitiveHardyInjection ThetaHardyFareyEstimate
open ThetaRationalRows (row)

def strips (B K : ℕ) : Finset (ℕ × ℕ) := (Icc 1 K ×ˢ Icc 1 B) ∪ (Icc 1 B ×ˢ Icc 1 K)

lemma strip_size (B K : ℕ) : (strips B K).card≤2*B*K := by
  calc
    _ ≤ K*B+B*K := by simpa [strips,card_product,Nat.card_Icc] using
        (card_union_le (Icc 1 K ×ˢ Icc 1 B) (Icc 1 B ×ˢ Icc 1 K))
    _ = _ := by ring

def covers (p B : ℕ) [Fact p.Prime] (y : ℝ) := ∀ h∈above p y,
  ∃ u b : ℕ,0<u ∧ 0<b ∧ u.Coprime b ∧ u*b≤B ∧ rowIndex p (u,b)=h

theorem outside {p B U K : ℕ} [Fact p.Prime] (hp : p%2=1) (k : 0<K) (bp : B<p) {y : ℝ}
    (coarse : covers p B y) (fine : allowance B K+(p:ℝ)/(U+1:ℕ)≤y) :
    above p y ⊆ (labels U).image (rowIndex p) ∪ (strips B K).image (rowIndex p) := by
  intro h high
  obtain ⟨u,b,hu,hb,c,prod,rfl⟩ := coarse h high
  have ub := (Nat.le_mul_of_pos_right u hb).trans prod
  have bb := (Nat.le_mul_of_pos_left b hu).trans prod
  by_cases thin : u≤K ∨ b≤K
  · apply mem_union_right _ (mem_image_of_mem _ ?_)
    rcases thin with low|low
    · exact mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr ⟨hu,low⟩,mem_Icc.mpr ⟨hb,bb⟩⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr ⟨hu,ub⟩,mem_Icc.mpr ⟨hb,low⟩⟩)
  have t : K<u ∧ K<b := by omega
  have ud : u*K≤B := (Nat.mul_le_mul_left u t.2.le).trans prod
  have bd : b*K≤B := (Nat.mul_le_mul_left b t.1.le).trans (by simpa [mul_comm] using prod)
  have kp : 0<(K:ℝ) := Nat.cast_pos.mpr k
  have ur : (u:ℝ)≤B/K := (le_div_iff₀ kp).mpr (by exact_mod_cast ud)
  have br : (b:ℝ)≤B/K := (le_div_iff₀ kp).mpr (by exact_mod_cast bd)
  have e := individual hp hu hb c (unit p u) (unit p b)
    (unit_coe hu (ub.trans_lt bp)) (unit_coe hb (bb.trans_lt bp))
  change |(row (slope p u b):ℝ)-(if u%2=1 ∧ b%2=1 then (p:ℝ)/(u*b:ℕ) else 0)|≤2*((u:ℝ)+b)+2 at e
  have err : (2:ℝ)*(u+b)+2≤allowance B K := by
    unfold allowance
    rw [mul_div_assoc]
    linarith only [ur,br]
  have hi := (mem_filter.mp high).2
  rw [abs_value hp] at hi
  change y< |(row (slope p u b):ℝ)| at hi
  have pp : 0≤(p:ℝ)/(U+1:ℕ) := by positivity
  by_cases par : u%2=1 ∧ b%2=1
  · rw [if_pos par] at e
    have bound : u*b≤U := by
      by_contra! H
      have f := abs_sub_abs_le_abs_sub (row (slope p u b):ℝ) ((p:ℝ)/(u*b:ℕ))
      rw [abs_of_nonneg (by positivity : 0≤(p:ℝ)/(u*b:ℕ))] at f
      have r := div_le_div_of_nonneg_left (Nat.cast_nonneg p) (show 0<((U+1:ℕ):ℝ) by positivity)
        (show ((U+1:ℕ):ℝ)≤(u*b:ℕ) by exact_mod_cast H)
      linarith only [hi,f,e,err,fine,r]
    exact mem_union_left _ (mem_image_of_mem _ (spec.mpr ⟨⟨hu,(Nat.le_mul_of_pos_right _ hb).trans bound⟩,
      ⟨hb,(Nat.le_mul_of_pos_left _ hu).trans bound⟩,par.1,par.2,c,bound⟩))
  · rw [if_neg par,sub_zero] at e
    linarith only [e,err,fine,pp,hi]

end Arxiv.«2501.03234».ThetaHardyInverseWindow
#print axioms Arxiv.«2501.03234».ThetaHardyInverseWindow.outside
