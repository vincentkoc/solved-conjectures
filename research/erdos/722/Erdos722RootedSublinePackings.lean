import Erdos722NestedSublineSubsystems
import Erdos722RootedPackingGrowth

/-! Infinite and numerical rooted packings with a nontrivial common S(3,6,u). -/
namespace Erdos722.SubsystemPacking
open Finset BlockRefinements PrescribedPacking
noncomputable section

/-- The labelled copies of a single design with six-point blocks have exactly the indicated
common local design in each pair; the definition records its complete block set. -/
def SixPointPacking (v u m b : ℕ) : Prop :=
  ∃ (D : DesignFamily v) (U : Finset (Fin v)) (W : Finset (DesignFamily v)),
    D.IsBlockDesign 3 6 ∧ U.card=u ∧ Local U (inside D U) 3 6 ∧
    (inside D U).card=b ∧ W.card=m ∧ RootedPacking D U W 3 6

theorem six_point_packing_at (a : ℕ) (ha : 0<a) (m : ℕ)
    (budget : 48*(m:ℝ)*incidenceCharge ((5^a)^2+1) (5^a+1) 3 6≤1) :
    SixPointPacking ((5^a)^2+1) (5^a+1) (m+1) ((5^a+1).choose 3/20) := by
  obtain ⟨D,U,design,size,loc,card,closed⟩ := six_point_subsystems a ha
  have low : 5≤5^a := Nat.le_self_pow (Nat.ne_of_gt ha) _
  have room : 2*U.card≤(5^a)^2+1 := by rw [size];nlinarith
  have large : 4*6≤(5^a)^2+1 := by nlinarith
  have outside := has_external design (by decide) (by omega) U (by rw [size]; nlinarith)
  obtain ⟨W,cW,P⟩ := fixed_subsystem_packing design (by decide) U closed outside
    (fun _ hr => rooted_charge_small room large (by decide : 2*3≤6) hr) m (by
      rw [size]; convert budget using 1; push_cast; ring)
  exact ⟨D,U,W,design,size,loc,by omega,cW,P⟩

/-- A linear-in-v subfamily for every positive tower height, with the prescribed
subsystem order 5^a+1 tending to infinity alongside the ambient order. -/
theorem six_point_growing_core (a : ℕ) (ha : 0<a) :
    SixPointPacking ((5^a)^2+1) (5^a+1) (((5^a)^2+1)/424673280+1) ((5^a+1).choose 3/20) := by
  let v := (5^a)^2+1
  obtain ⟨D,U,design,size,loc,card,closed⟩ := six_point_subsystems a ha
  have low : 5≤5^a := Nat.le_self_pow (Nat.ne_of_gt ha) _
  have room : 2*U.card≤v := by rw [size];dsimp [v];nlinarith
  have large : 4*6≤v := by dsimp [v]; nlinarith
  have outside := has_external design (by decide) (by omega) U (by rw [size]; nlinarith)
  have coeff : 8*6*3*packingFactor 6=424673280 := by decide
  have cost : 8*6*(v/424673280)*3*packingFactor 6≤v^(6-2*3+1) := by
    change _ ≤ v^1
    rw [pow_one]
    calc
      _ = (v/424673280)*(8*6*3*packingFactor 6) := by ring
      _ ≤ v := by rw [coeff];exact Nat.div_mul_le_self ..
  obtain ⟨W,cW,P⟩ := power_subsystem_packing design (by decide) (by decide) U room large closed outside _ cost
  exact ⟨D,U,W,design,size,loc,by omega,cW,P⟩

theorem twenty_eight_designs_common_130 : SixPointPacking 626 26 28 130 := by
  apply six_point_packing_at 2 (by decide) 27
  norm_num [incidenceCharge,incidenceNumber,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial_succ,Nat.factorial]

theorem nine_hundred_ninety_three_designs_common_16275 : SixPointPacking 15626 126 993 16275 := by
  have blocks : (126:ℕ).choose 3/20=16275 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial_succ,Nat.factorial]
  have h := six_point_packing_at 3 (by decide) 992 (by
    norm_num [incidenceCharge,incidenceNumber,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial_succ,Nat.factorial])
  norm_num only [Nat.reducePow,Nat.reduceAdd,blocks] at h
  exact h

#print axioms six_point_packing_at
#print axioms six_point_growing_core
#print axioms twenty_eight_designs_common_130
#print axioms nine_hundred_ninety_three_designs_common_16275
end
end Erdos722.SubsystemPacking
