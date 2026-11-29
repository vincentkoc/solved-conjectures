import ThetaOddHyperbolaCount
import ThetaPrimitiveHardyInjection

/-! Odd lattice points in a hyperbola and their common-divisor sublattices. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaOddHyperbolaLattice
open ThetaOddHyperbolaCount ThetaPrimitiveHardyInjection ThetaHardyExtremeCutoff

def box (H : ℕ) := ((Icc 1 H) ×ˢ (Icc 1 H)).filter fun z : ℕ × ℕ =>
  z.1%2=1 ∧ z.2%2=1 ∧ z.1*z.2≤H

lemma box_iff {H a b : ℕ} : (a,b)∈box H ↔ a%2=1 ∧ b%2=1 ∧ a*b≤H := by
  simp only [box,mem_filter,mem_product,mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨ha,hb,ht⟩
    exact ⟨⟨⟨by omega,(Nat.le_mul_of_pos_right _ (by omega : 0<b)).trans ht⟩,
      ⟨by omega,(Nat.le_mul_of_pos_left _ (by omega : 0<a)).trans ht⟩⟩,ha,hb,ht⟩

lemma half_lt (i n : ℕ) : i<half n ↔ 2*i+1≤n := by unfold half;omega

theorem box_card (H : ℕ) : (box H).card=raw H := by
  let F := (range (half H)).sigma fun i => range (half (H/(2*i+1)))
  have e : F.card=raw H := by simp [F,raw]
  rw [←e]
  refine card_bij' (fun z _ => ⟨z.1/2,z.2/2⟩) (fun z _ => (2*z.1+1,2*z.2+1)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,ht⟩ := box_iff.mp h
    have eq1 : 2*(a/2)+1=a := by omega
    have eq2 : 2*(b/2)+1=b := by omega
    apply mem_sigma.mpr
    simp only [mem_range,half_lt,eq1,eq2]
    exact ⟨(Nat.le_mul_of_pos_right _ (by omega : 0<b)).trans ht,
      (Nat.le_div_iff_mul_le (by omega : 0<a)).mpr (by rwa [mul_comm])⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    simp only [mem_range,half_lt] at ha hb
    exact box_iff.mpr ⟨by omega,by omega,by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp hb⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := box_iff.mp h
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  · rintro ⟨a,b⟩ _
    simp
    omega

def subbox (H k : ℕ) := (box H).filter fun z => k∣z.1 ∧ k∣z.2

theorem subbox_card {k : ℕ} (hk : k%2=1) (H : ℕ) : (subbox H k).card=raw (H/(k*k)) := by
  rw [←box_card]
  have pos : 0<k := by omega
  apply card_bij' (fun z _ => (z.1/k,z.2/k)) (fun z _ => (k*z.1,k*z.2))
  · rintro ⟨a,b⟩ h
    obtain ⟨h,ha,hb⟩ := mem_filter.mp h
    obtain ⟨pa,pb,ht⟩ := box_iff.mp h
    have odd (n : ℕ) (hn : n%2=1) (dk : k∣n) : (n/k)%2=1 := by
      have z := Nat.div_mul_cancel dk
      have O : Odd (n/k*k) := by rw [z];exact Nat.odd_iff.mpr hn
      exact Nat.odd_iff.mp (Nat.odd_mul.mp O).1
    apply box_iff.mpr ⟨odd a pa ha,odd b pb hb,?_⟩
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos pos pos)).mpr
    simpa only [show a/k*(b/k)*(k*k)=(a/k*k)*(b/k*k) by ring,Nat.div_mul_cancel ha,Nat.div_mul_cancel hb] using ht
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,ht⟩ := box_iff.mp h
    have O := Nat.odd_iff.mpr hk
    refine mem_filter.mpr ⟨box_iff.mpr ⟨Nat.odd_iff.mp (O.mul (Nat.odd_iff.mpr ha)),
      Nat.odd_iff.mp (O.mul (Nat.odd_iff.mpr hb)),?_⟩,dvd_mul_right ..,dvd_mul_right ..⟩
    convert (Nat.le_div_iff_mul_le (Nat.mul_pos pos pos)).mp ht using 1
    ring
  · rintro ⟨a,b⟩ h
    obtain ⟨_,ha,hb⟩ := mem_filter.mp h
    exact Prod.ext (Nat.mul_div_cancel' ha) (Nat.mul_div_cancel' hb)
  · rintro ⟨a,b⟩ _
    simp [Nat.mul_div_cancel_left _ pos]

lemma even_empty {k : ℕ} (hk : k%2≠1) (H : ℕ) : subbox H k=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ h
  obtain ⟨hb,ha,_⟩ := mem_filter.mp h
  exact hk (Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr (box_iff.mp hb).1) ha))

lemma primitive (H : ℕ) : labels H=(box H).filter (fun z => z.1.Coprime z.2) := by
  ext ⟨a,b⟩
  simp only [spec,mem_filter,box_iff]
  constructor
  · tauto
  · rintro ⟨⟨ha,hb,ht⟩,hc⟩
    exact ⟨⟨by omega,(Nat.le_mul_of_pos_right _ (by omega : 0<b)).trans ht⟩,
      ⟨by omega,(Nat.le_mul_of_pos_left _ (by omega : 0<a)).trans ht⟩,ha,hb,hc,ht⟩

#print axioms box_card
#print axioms subbox_card
#print axioms primitive
end Arxiv.«2501.03234».ThetaOddHyperbolaLattice
