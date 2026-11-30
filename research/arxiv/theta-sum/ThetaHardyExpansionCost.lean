import ThetaHardyRowFactors
import ThetaHardyInteractionMass

/-! The finite row-interaction expansion has a uniform exponential cost. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyExpansionCost
open ThetaHardyRowInteractions ThetaHardyInteractionCharges ThetaHardyIndependentShifts
open ThetaHardyRowFactors ThetaHardyInteractionProduct ThetaHardyInteractionMass ThetaHardyDivisorMass
open ThetaHardyFlipTerms ThetaProfiniteUnits ThetaHardyPowerTail ThetaHardyPowerPeriods ThetaSignedExtremeSpectrum

def bank (l : List Prime) := (l.map Subtype.val).toFinset

lemma used_count (D : Finset ℕ) (l : List Prime) (nd : (l.map Subtype.val).Nodup) (sub : D⊆bank l) :
    used D l=D.card := by
  have id (j : List Prime) : ((j.filter (fun p => p.1∈D)).map Subtype.val)=
      (j.map Subtype.val).filter (fun p => p∈D) := by
    induction j with
    | nil => rfl
    | cons p j ih => by_cases h : p.1∈D <;> simp [h,ih]
  have eq : (bank l).filter (fun p => p∈D)=D := by ext p;simp only [mem_filter];exact and_iff_right_of_imp (fun h => sub h)
  rw [bank,List.filter_toFinset] at eq
  have H := congrArg Finset.card eq
  rw [List.toFinset_card_of_nodup (nd.filter _),←id,List.length_map] at H
  exact H

def charge (D : Finset ℕ) (t d ρ : ℝ) (z : ℕ×ℕ) := size D t d z*ρ⁻¹^D.card

lemma individual (D : Finset ℕ) {t ρ : ℝ} (ht : 0≤t) (hr : 0<ρ) (d : ℝ) (z : ℕ×ℕ) :
    charge D t d ρ z≤(2*t)*(penalty (2*ρ⁻¹) D*mass d z) := by
  by_cases h : 2≤D.card
  · have nn : (D.card:ℝ)+1≤(2:ℝ)^D.card := by exact_mod_cast D.card.lt_two_pow_self
    have p : 0≤ mass d z := positive _ _
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left nn (mul_nonneg (by norm_num : (0:ℝ)≤2) ht)) p) (pow_nonneg (inv_nonneg.mpr hr.le) D.card)
    simp only [charge,size,penalty,if_pos h,mul_pow,mass] at *
    linarith only [H]
  · simp [charge,size,penalty,h]

theorem product (l : List Prime) (nd : (l.map Subtype.val).Nodup)
    {d t ρ σ : ℝ} (hd : 0<d) (ht : 0≤t) (hr : 0<ρ) (hs : 0≤σ) (sc : ∀ p∈l,scale p.1 d≤σ)
    (small : ((bank l).card:ℝ)*(2*ρ⁻¹*σ)≤1/2) (x : G) (R : Finset (ℕ×ℕ)) :
    (∏ z∈R,cost ρ l (row (bank l) ht d z x))≤
      exp ((2*t)*(2*(((bank l).card:ℝ)*(2*ρ⁻¹*σ))^2)*(∑' z,mass d z)) := by
  let S := bank l
  have mem {p : ℕ} (hp : p∈S) : ∃ q∈l,q.1=p := List.mem_map.mp (List.mem_toFinset.mp hp)
  have primes (p : ℕ) (hp : p∈S) : p.Prime := by obtain ⟨q,_,rfl⟩ := mem hp;exact q.2
  have scales (p : ℕ) (hp : p∈S) : scale p d≤σ := by obtain ⟨q,hq,rfl⟩ := mem hp;exact sc q hq
  let C (z : ℕ×ℕ) := charge (mask S z) t d ρ z
  have eq (z : ℕ×ℕ) : cost ρ l (row S ht d z x)=1+C z := by
    simp only [cost,row,C,charge]
    rw [used_count (mask S z) l nd (filter_subset ..)]
  have pos (z : ℕ×ℕ) : 0≤C z := mul_nonneg (size_nonneg _ ht _ _) (pow_nonneg (inv_nonneg.mpr hr.le) _)
  have B := sum_bound S primes hd (mul_nonneg (by norm_num) (inv_nonneg.mpr hr.le)) hs scales small R
  have H := sum_le_sum (s:=R) (fun z _ => individual (mask S z) ht hr d z)
  rw [←mul_sum] at H
  have E : ∑ z∈R,C z≤(2*t)*(2*((S.card:ℝ)*(2*ρ⁻¹*σ))^2)*(∑' z,mass d z) :=
    H.trans ((mul_le_mul_of_nonneg_left B (by positivity)).trans_eq (by ring))
  calc
    _ = ∏ z∈R,(1+C z) := prod_congr rfl (fun z _ => eq z)
    _ ≤ ∏ z∈R,exp (C z) := prod_le_prod (fun z _ => by linarith only [pos z]) (fun z _ => by linarith only [add_one_le_exp (C z)])
    _ = exp (∑ z∈R,C z) := (Real.exp_sum ..).symm
    _ ≤ _ := exp_le_exp.mpr E

#print axioms product
end Arxiv.«2501.03234».ThetaHardyExpansionCost
