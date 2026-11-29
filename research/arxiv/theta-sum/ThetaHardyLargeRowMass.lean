import ThetaHardyTotalLabelWeight
import ThetaHardyThresholdWindows

/-! Upper and lower hyperbolas also enclose the absolute mass of all large original rows. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyLargeRowMass
open ThetaHardyTotalLabelWeight ThetaPrimitiveLayerMass ThetaHardyExtremeCutoff
open ThetaHardyThresholdSandwich ThetaPrimitiveHardyInjection ThetaExtremeHardyLabels
open ThetaRationalRows (row)

def magnitude (p h : ℕ) : ℝ := |(S' h p:ℝ)|/p
def subtotal (p : ℕ) (y : ℝ) := ∑ h∈above p y,magnitude p h
def imageMass (p H : ℕ) [Fact p.Prime] := ∑ h∈(labels H).image (rowIndex p),magnitude p h

theorem subset_error {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hHp : H≤p.sqrt)
    (hcap : 2*H^2<p) {A : Finset (ℕ × ℕ)} (sub : A ⊆ labels H) :
    |(∑ h∈A.image (rowIndex p),magnitude p h)-(∑ z∈A,(1:ℝ)/(z.1*z.2:ℕ))|≤(A.card:ℝ)*((cost p:ℝ)/p) := by
  have pp := (Fact.out : p.Prime).pos
  have ppos : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have inj := injective_of_small (hHp.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)) hcap
  rw [sum_image (inj.mono sub),←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _z∈A,(cost p:ℝ)/p := by
      apply sum_le_sum
      rintro ⟨u,b⟩ hz
      obtain ⟨hu,hb,ou,ob,c,_⟩ := spec.mp (sub hz)
      have e := uniform hp hu.1 (hu.2.trans hHp) hb.1 (hb.2.trans hHp) c
      rw [if_pos ⟨ou,ob⟩] at e
      have v := abs_abs_sub_abs_le_abs_sub (row (slope p u b):ℝ) ((p:ℝ)/(u*b:ℕ))
      rw [abs_of_nonneg (by positivity : 0≤(p:ℝ)/(u*b:ℕ))] at v
      rw [magnitude,abs_value hp]
      change abs (|(row (slope p u b):ℝ)|/p-1/(u*b:ℕ))≤_
      rw [show (1:ℝ)/(u*b:ℕ)=((p:ℝ)/(u*b:ℕ))/p by field_simp]
      rw [←sub_div,abs_div,abs_of_pos ppos]
      exact div_le_div_of_nonneg_right (v.trans e) ppos.le
    _ = _ := by simp

theorem approximation {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hHp : H≤p.sqrt)
    (hcap : 2*H^2<p) :
    |imageMass p H-W H|≤((labels H).card:ℝ)*((cost p:ℝ)/p) :=
  subset_error hp hHp hcap Subset.rfl

lemma inside {p L : ℕ} [Fact p.Prime] (hp : p%2=1) (hL : L≤p.sqrt)
    {y : ℝ} (hy : y+cost p<(p:ℝ)/L) : imageMass p L≤ subtotal p y :=
  sum_le_sum_of_subset_of_nonneg (inner hp hL hy) (fun _ _ _ => by unfold magnitude;positivity)

lemma outside {p U : ℕ} [Fact p.Prime] (hp : p%2=1) {y : ℝ}
    (hy : cost p+(p:ℝ)/(U+1:ℕ)≤y) : subtotal p y≤ imageMass p U :=
  sum_le_sum_of_subset_of_nonneg (outer hp hy) (fun _ _ _ => by unfold magnitude;positivity)

#print axioms approximation
#print axioms inside
#print axioms outside
end Arxiv.«2501.03234».ThetaHardyLargeRowMass
