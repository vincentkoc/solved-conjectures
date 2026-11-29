import ThetaConductorDivisibilityFactors
import ThetaProductEnclosure

/-! The Euler product for the mean local weight converges, with a quadratic tail in its prime cutoff. -/
namespace Arxiv.«2501.03234».ThetaMeanConductorProduct
open Finset Filter Real ThetaConductorFactorProduct ThetaConductorDivisibilityFactors
open ThetaRamificationRatio ThetaOddPrimorialModel
noncomputable section

def productValue := ∏' t : OddPrime,expected t

theorem convex (t : OddPrime) : expected t=1-1/(t.val:ℝ)+
    (1/(t.val:ℝ)-1/(t.val:ℝ)^2)*minimum t+(1/(t.val:ℝ)^2)*ratio t := by
  dsimp [expected,first,second,minimum];ring

theorem bounds (t : OddPrime) : 0 ≤ expected t ∧ expected t ≤ 1 := by
  let x := (t.val:ℝ)
  have hx : 1 ≤ x := by dsimp [x];exact_mod_cast t.property.1.one_le
  have hx₀ := zero_lt_one.trans_le hx
  have a : 0 ≤ 1-1/x := sub_nonneg.mpr ((div_le_one hx₀).mpr hx)
  have b : 0 ≤ 1/x-1/x^2 := sub_nonneg.mpr (one_div_le_one_div_of_le hx₀ (by nlinarith only [hx,sq_nonneg (x-1)]))
  have d : 0 ≤ 1/x^2 := by positivity
  have ⟨M,N⟩ := ThetaConductorLowerEnvelope.local_bounds t
  have R := ratio_bounds t
  rw [convex]
  change 0 ≤ 1-1/x+(1/x-1/x^2)*minimum t+(1/x^2)*ratio t ∧ _
  constructor
  · exact add_nonneg (add_nonneg a (mul_nonneg b M)) (mul_nonneg d R.1.le)
  · change 1-1/x+(1/x-1/x^2)*minimum t+(1/x^2)*ratio t ≤ 1
    linarith only [mul_le_of_le_one_right b N,mul_le_of_le_one_right d R.2]

theorem loss (t : OddPrime) : 1-expected t ≤ (16/(t.val:ℝ)^2)/(t.val:ℝ) := by
  have ht := t.property.1.one_lt
  have pos := Nat.cast_pos (α:=ℝ).mpr t.property.1.pos
  have ne : ¬t.val^2∣t.val := fun h => by
    have a := Nat.le_of_dvd t.property.1.pos h
    exact (Nat.lt_irrefl t.val) ((show t.val<t.val^2 by simpa only [pow_two,mul_one] using (Nat.mul_lt_mul_of_pos_left ht t.property.1.pos)).trans_le a)
  have h : 1-minimum t ≤ 16/(t.val:ℝ)^2 := by simpa [localWeight,ne] using deficit t t.val
  have D : 0 ≤ second t := mul_nonneg (ratio_bounds t).1.le (sub_nonneg.mpr (ThetaPrimitiveConductorCount.factor_bounds t.property.2).2)
  have E : 0 ≤ second t/(t.val:ℝ)^2 := div_nonneg D (sq_nonneg _)
  have H := div_le_div_of_nonneg_right h pos.le
  dsimp only [expected,first]
  linarith only [H,E,show (1-minimum t)/(t.val:ℝ)= -((minimum t-1)/(t.val:ℝ)) by ring]

theorem product : HasProd expected productValue := by
  let F := fun s : Finset OddPrime => ∏ t∈s,expected t
  have anti : Antitone F := fun _ _ hs => prod_le_prod_of_subset_of_le_one hs
    (fun i _ => (bounds i).1) (fun i _ _ => (bounds i).2)
  have bdd : BddBelow (Set.range F) := ⟨0,by rintro _ ⟨s,rfl⟩;exact prod_nonneg (fun t _ => (bounds t).1)⟩
  have H : HasProd expected (⨅ s,F s) := tendsto_atTop_ciInf anti bdd
  exact H.multipliable.hasProd

theorem enclosure {Y : ℕ} (hY : 0<Y) (s : Finset OddPrime) (hs : ∀ t : OddPrime,t.val ≤ Y → t∈s) :
    (∏ t∈s,expected t)-16/(Y:ℝ)^2 ≤ productValue ∧ productValue ≤ ∏ t∈s,expected t := by
  let F := fun v : Finset OddPrime => ∏ t∈v,expected t
  have e (v : Finset OddPrime) : 1-F v ≤ ∑ t∈v,(16/(t.val:ℝ)^2)/(t.val:ℝ) := by
    classical
    induction v using Finset.induction_on with
    | empty => simp [F]
    | insert t v ht ih =>
      dsimp only [F] at ih ⊢
      rw [prod_insert ht,sum_insert ht]
      have B : F v ≤ 1 := prod_le_one (fun i _ => (bounds i).1) (fun i _ => (bounds i).2)
      have E := mul_le_of_le_one_right (sub_nonneg.mpr (bounds t).2) B
      dsimp only [F] at E
      linarith only [E,ih,loss t]
  have H : ∀ᶠ v : Finset OddPrime in atTop,F s-16/(Y:ℝ)^2 ≤ F v ∧ F v ≤ F s := by
    filter_upwards [eventually_ge_atTop s] with v hv
    let u := v\s
    have h (t : OddPrime) (ht : t∈u) : Y<t.val := lt_of_not_ge (fun x => (mem_sdiff.mp ht).2 (hs t x))
    have hw := ThetaProductEnclosure.reciprocal hY u h
    have U : (∑ t∈u,(16/(t.val:ℝ)^2)/(t.val:ℝ)) ≤ (∑ t∈u,1/(t.val:ℝ)^2)*(16/(Y:ℝ)) := by
      rw [sum_mul]
      apply sum_le_sum
      intro t ht
      have L := one_div_le_one_div_of_le (Nat.cast_pos (α:=ℝ).mpr hY) (show (Y:ℝ) ≤ t.val by exact_mod_cast (h t ht).le)
      convert mul_le_mul_of_nonneg_left L (by positivity : 0 ≤ 16/(t.val:ℝ)^2) using 1 <;> ring
    have W : 1-F u ≤ 16/(Y:ℝ)^2 := (e u).trans (U.trans ((mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (by ring)))
    have P : F u*F s=F v := prod_sdiff hv
    have Z : 0 ≤ F u := prod_nonneg (fun i _ => (bounds i).1)
    have S : F s ≤ 1 := prod_le_one (fun i _ => (bounds i).1) (fun i _ => (bounds i).2)
    have V : F u ≤ 1 := prod_le_one (fun i _ => (bounds i).1) (fun i _ => (bounds i).2)
    refine ⟨?_,prod_le_prod_of_subset_of_le_one hv (fun i _ => (bounds i).1) (fun i _ _ => (bounds i).2)⟩
    linarith only [P,mul_le_of_le_one_right (sub_nonneg.mpr V) S,W]
  exact ⟨ge_of_tendsto product (H.mono fun _ h => h.1),le_of_tendsto product (H.mono fun _ h => h.2)⟩

#print axioms convex
#print axioms loss
#print axioms product
#print axioms enclosure
end
end Arxiv.«2501.03234».ThetaMeanConductorProduct
