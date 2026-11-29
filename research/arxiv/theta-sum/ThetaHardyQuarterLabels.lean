import ThetaHardyWedgeCounts
import ThetaHardyPowerPeriods

/-! A quarter of the primitive labels have each sign, up to a linear counting error. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardyQuarterLabels
open ThetaHardyWedgeCounts ThetaRowCorrelations ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection
open ThetaHardyPowerPeriods ThetaCotangentTriangle

def signValue (neg : Bool) : ℝ := if neg then -1 else 1
def chosen (p H : ℕ) (neg : Bool) := (wedge H).filter fun z => polarity p z=signValue neg

lemma swap_mem {z : ℕ × ℕ} {H : ℕ} (hz : z∈labels H) : z.swap∈labels H := by
  obtain ⟨a,b⟩ := z
  obtain ⟨ha,hb,oa,ob,c,pr⟩ := spec.mp hz
  exact spec.mpr ⟨hb,ha,ob,oa,c.symm,by rwa [mul_comm]⟩

lemma half_card (H : ℕ) : (labels H).card≤2*(wedge H).card := by
  let A := labels H
  have inc : A ⊆ wedge H ∪ (wedge H).image Prod.swap := by
    rintro ⟨a,b⟩ hz
    by_cases le : b≤a
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,le⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨swap_mem hz,le_of_lt (by omega)⟩,rfl⟩)
  have C := (card_le_card inc).trans (card_union_le ..)
  have I : ((wedge H).image Prod.swap).card ≤ (wedge H).card := card_image_le
  change A.card≤_
  omega

lemma value {p H : ℕ} (hp : p.Prime) (hHp : H<p) {z : ℕ × ℕ} (hz : z∈labels H) :
    polarity p z=rowSign p z := by
  rcases z with ⟨u,b⟩
  obtain ⟨hu,hb,ou,ob,hc,_⟩ := spec.mp hz
  have cp : p.Coprime b := hp.coprime_iff_not_dvd.mpr (fun d => (hb.2.trans_lt hHp).not_ge (Nat.le_of_dvd hb.1 d))
  simp only [polarity,rowSign,wave,if_pos (show p.Coprime b ∧ b%2=1 ∧ u%2=1 ∧ u.Coprime b from ⟨cp,ob,ou,hc⟩)]

lemma dichotomy {p H : ℕ} (hp : p.Prime) (hHp : H<p) {z : ℕ × ℕ} (hz : z∈labels H) :
    polarity p z=1 ∨ polarity p z= -1 := by
  rw [value hp hHp hz]
  unfold rowSign reciprocalSign
  split_ifs <;> norm_num

theorem exact {p H : ℕ} (hp : p.Prime) (hHp : H<p) (neg : Bool) :
    2*((chosen p H neg).card:ℝ)=(wedge H).card+signValue neg*charge p H := by
  rw [chosen,card_eq_sum_ones,Nat.cast_sum,sum_filter,card_eq_sum_ones,Nat.cast_sum,charge,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  rcases dichotomy hp hHp (mem_filter.mp hz).1 with h|h <;>
    cases neg <;> norm_num [signValue,h]

theorem lower {p H : ℕ} (hp : p.Prime) (hHp : H<p) (neg : Bool) :
    ((labels H).card:ℝ)-10*H≤4*(chosen p H neg).card := by
  have v := exact hp hHp neg
  have r := abs_le.mp (bound p H)
  have c : ((labels H).card:ℝ)≤2*(wedge H).card := by exact_mod_cast half_card H
  cases neg <;> simp [signValue] at v <;> linarith

#print axioms exact
#print axioms lower
end Arxiv.«2501.03234».ThetaHardyQuarterLabels
