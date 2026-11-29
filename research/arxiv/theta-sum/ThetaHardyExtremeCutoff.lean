import ThetaExtremeHardyLabels

/-! Exact identification of all original Hardy rows above each separated height threshold. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyExtremeCutoff
open ThetaExtremeHardyLabels ThetaHardyFareyEstimate ThetaRationalRows ThetaSignedRowRemainder

def cost (p : ℕ) := 4*p.sqrt+2
def eligible (p H : ℕ) : Prop := 0<H ∧ H ≤ p.sqrt ∧ cost p*((H+1)*(2*H+1))<p
def cutoff (p H : ℕ) : ℝ := 2*p/(2*(H : ℝ)+1)
def labels (H : ℕ) := ((Icc 1 H) ×ˢ (Icc 1 H)).filter fun z : ℕ × ℕ =>
  z.1%2=1 ∧ z.2%2=1 ∧ z.1.Coprime z.2 ∧ z.1*z.2 ≤ H
def extreme (p H : ℕ) := (evenRows p).filter fun h => cutoff p H < |(S' h p : ℝ)|

lemma gaps {p H : ℕ} (h : eligible p H) :
    (cost p : ℝ)+cutoff p H < p/(H : ℝ) ∧
    (cost p : ℝ)+(p : ℝ)/(H+1 : ℕ)<cutoff p H := by
  have hpos : (0 : ℝ)<H := Nat.cast_pos.mpr h.1
  have hc : (cost p : ℝ)*((H+1)*(2*H+1) : ℕ)<p := by exact_mod_cast h.2.2
  push_cast at hc
  have hz : (0 : ℝ) ≤ cost p := Nat.cast_nonneg _
  unfold cutoff
  push_cast
  constructor <;> field_simp <;> nlinarith only [hc,hz,mul_nonneg hz hpos.le]

theorem at_pair {p H u v : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H)
    (hu : 0<u) (huN : u ≤ p.sqrt) (hv : 0<v) (hvN : v ≤ p.sqrt) (hc : u.Coprime v) :
    rowIndex p (u,v) ∈ extreme p H ↔ u%2=1 ∧ v%2=1 ∧ u*v ≤ H := by
  rw [extreme,mem_filter]
  simp only [source_mem hp,true_and,abs_value hp]
  have hNp := Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt
  have he := individual hp hu hv hc (unit p u) (unit p v)
    (unit_coe hu (huN.trans_lt hNp)) (unit_coe hv (hvN.trans_lt hNp))
  have hC : 2*((u : ℝ)+v)+2 ≤ cost p := by
    unfold cost
    push_cast
    have h₁ : (u : ℝ) ≤ p.sqrt := by exact_mod_cast huN
    have h₂ : (v : ℝ) ≤ p.sqrt := by exact_mod_cast hvN
    linarith
  change |(row (slope p u v) : ℝ)-_| ≤ _ at he
  have hm := he.trans hC
  obtain ⟨hg₁,hg₂⟩ := gaps hH
  have hpr : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hq : (0 : ℝ)<(u*v : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hu hv)
  have hg : (cost p : ℝ) < cutoff p H :=
    lt_of_le_of_lt (by have := div_nonneg hpr (Nat.cast_nonneg (α:=ℝ) (H+1));linarith) hg₂
  by_cases h : u%2=1 ∧ v%2=1
  · rw [if_pos h] at hm
    obtain ⟨hl,hh⟩ := abs_le.mp hm
    by_cases hqH : u*v ≤ H
    · simp only [h.1,h.2,hqH,and_self,iff_true]
      have hlow : (p : ℝ)/H ≤ (p : ℝ)/(u*v : ℕ) :=
        div_le_div_of_nonneg_left hpr hq (by exact_mod_cast hqH)
      have ha := le_abs_self (row (slope p u v) : ℝ)
      linarith only [ha,hl,hg₁,hlow]
    · simp only [hqH,and_false,iff_false,not_lt]
      have hhi : (p : ℝ)/(u*v : ℕ) ≤ (p : ℝ)/(H+1 : ℕ) :=
        div_le_div_of_nonneg_left hpr (by positivity) (by exact_mod_cast (show H+1 ≤ u*v by omega))
      apply abs_le.mpr
      constructor
      · linarith only [hl,div_nonneg hpr hq.le,hg]
      · linarith only [hh,hhi,hg₂]
  · rw [if_neg h,sub_zero] at hm
    have hn : ¬(u%2=1 ∧ v%2=1 ∧ u*v ≤ H) := fun hh => h ⟨hh.1,hh.2.1⟩
    simp only [hn,iff_false,not_lt]
    exact hm.trans hg.le

theorem exact_set {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H) :
    extreme p H=(labels H).image (rowIndex p) := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,v,hu,huN,hv,hvN,hc,he⟩ := of_source hp (mem_filter.mp hi).1
    have h := (at_pair hp hH hu huN hv hvN hc).mp (he ▸ hi)
    have huH := (Nat.le_mul_of_pos_right u hv).trans h.2.2
    have hvH := (Nat.le_mul_of_pos_left v hu).trans h.2.2
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu,huH⟩,mem_Icc.mpr ⟨hv,hvH⟩⟩,h.1,h.2.1,hc,h.2.2⟩,he⟩
  · intro hi
    obtain ⟨⟨u,v⟩,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨hr,ho₁,ho₂,hc,hb⟩ := mem_filter.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp hr
    obtain ⟨hu,huH⟩ := mem_Icc.mp hu
    obtain ⟨hv,hvH⟩ := mem_Icc.mp hv
    exact (at_pair hp hH hu (huH.trans hH.2.1) hv (hvH.trans hH.2.1) hc).mpr ⟨ho₁,ho₂,hb⟩

theorem eventually_eligible {H : ℕ} (hH : 0<H) : ∀ᶠ p : ℕ in atTop, eligible p H := by
  let D := (H+1)*(2*H+1)
  filter_upwards [eventually_ge_atTop ((8*D+H+1)^2)] with p hp
  have hN : 8*D+H+1 ≤ p.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hp)
  refine ⟨hH,by omega,?_⟩
  change (4*p.sqrt+2)*D < p
  have hm := Nat.mul_le_mul_right p.sqrt (show 8*D+1 ≤ p.sqrt by omega)
  nlinarith only [hm,Nat.sqrt_le p,hN,Nat.zero_le (H*p.sqrt)]

#print axioms exact_set
#print axioms eventually_eligible
end Arxiv.«2501.03234».ThetaHardyExtremeCutoff
