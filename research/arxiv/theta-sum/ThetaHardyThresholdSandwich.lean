import ThetaPrimitiveHardyInjection

/-! Two hyperbolas enclose every canonical Hardy row above any real threshold. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyThresholdSandwich
open ThetaPrimitiveHardyInjection ThetaHardyExtremeCutoff ThetaExtremeHardyLabels
open ThetaRationalRows (row)
open ThetaHardyFareyEstimate ThetaSignedRowRemainder

def above (p : ℕ) (y : ℝ) := (evenRows p).filter fun h => y < |(S' h p : ℝ)|

lemma uniform {p u b : ℕ} [Fact p.Prime] (hp : p%2=1)
    (hu : 0<u) (hub : u ≤ p.sqrt) (hb : 0<b) (hbb : b ≤ p.sqrt) (hc : u.Coprime b) :
    |(row (slope p u b) : ℝ)-(if u%2=1 ∧ b%2=1 then (p:ℝ)/(u*b:ℕ) else 0)| ≤ cost p := by
  have small := Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt
  have he := individual hp hu hb hc (unit p u) (unit p b)
    (unit_coe hu (hub.trans_lt small)) (unit_coe hb (hbb.trans_lt small))
  apply he.trans
  unfold cost
  push_cast
  have h1 : (u:ℝ)≤p.sqrt := by exact_mod_cast hub
  have h2 : (b:ℝ)≤p.sqrt := by exact_mod_cast hbb
  linarith

theorem inner {p L : ℕ} [Fact p.Prime] (hp : p%2=1) (hL : L≤p.sqrt) {y : ℝ}
    (h : y+cost p < (p:ℝ)/L) : (labels L).image (rowIndex p) ⊆ above p y := by
  rintro i hi
  obtain ⟨⟨u,b⟩,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hu,hb,hou,hob,hc,hprod⟩ := spec.mp hz
  have e := uniform hp hu.1 (hu.2.trans hL) hb.1 (hb.2.trans hL) hc
  rw [if_pos ⟨hou,hob⟩] at e
  apply mem_filter.mpr ⟨source_mem hp _,?_⟩
  rw [abs_value hp]
  have hm : (p:ℝ)/L≤(p:ℝ)/(u*b:ℕ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.mul_pos hu.1 hb.1) (by exact_mod_cast hprod)
  linarith only [h,hm,(abs_le.mp e).1,le_abs_self (row (slope p u b) : ℝ)]

theorem outer {p U : ℕ} [Fact p.Prime] (hp : p%2=1) {y : ℝ}
    (h : cost p+(p:ℝ)/(U+1:ℕ)≤y) : above p y ⊆ (labels U).image (rowIndex p) := by
  intro i hi
  obtain ⟨hrow,high⟩ := mem_filter.mp hi
  obtain ⟨u,b,hu,hub,hb,hbb,hc,rfl⟩ := of_source hp hrow
  rw [abs_value hp] at high
  have e := uniform hp hu hub hb hbb hc
  have nonneg : 0≤(p:ℝ)/(U+1:ℕ) := by positivity
  by_cases par : u%2=1 ∧ b%2=1
  · rw [if_pos par] at e
    have qpos : (0:ℝ)<(u*b:ℕ) := by exact_mod_cast Nat.mul_pos hu hb
    have hbound : u*b≤U := by
      by_contra! H
      have hm : (p:ℝ)/(u*b:ℕ)≤(p:ℝ)/(U+1:ℕ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast H)
      have tri := abs_sub_abs_le_abs_sub (row (slope p u b) : ℝ) ((p:ℝ)/(u*b:ℕ))
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) qpos.le)] at tri
      linarith only [h,high,e,tri,hm]
    exact mem_image.mpr ⟨(u,b),spec.mpr ⟨⟨hu,(Nat.le_mul_of_pos_right _ hb).trans hbound⟩,
      ⟨hb,(Nat.le_mul_of_pos_left _ hu).trans hbound⟩,par.1,par.2,hc,hbound⟩,rfl⟩
  · rw [if_neg par,sub_zero] at e
    linarith

theorem counts {p L U : ℕ} [Fact p.Prime] (hp : p%2=1) (hL : L≤p.sqrt)
    (hcap : 2*L^2<p) {y : ℝ} (hl : y+cost p < (p:ℝ)/L) (hu : cost p+(p:ℝ)/(U+1:ℕ)≤y) :
    (labels L).card ≤ (above p y).card ∧ (above p y).card ≤ (labels U).card := by
  have inj := injective_of_small (hL.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)) hcap
  have low := card_le_card (inner hp hL hl)
  rw [card_image_of_injOn inj] at low
  exact ⟨low,(card_le_card (outer hp hu)).trans card_image_le⟩

#print axioms inner
#print axioms outer
#print axioms counts
end Arxiv.«2501.03234».ThetaHardyThresholdSandwich
