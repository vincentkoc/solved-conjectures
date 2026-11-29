import Erdos722MovingGapParameters
import Erdos722CubicPackingBudget

/-! # Many five-point Steiner systems with vanishing overlap after arbitrary relabelling -/
namespace Erdos722.BlockRefinements
open Finset Real Erdos722.RefinementPacking
noncomputable section

def relativeThreshold (d : ℕ) : ℝ :=
  (1+2*gapParameter d)*(2/(((4:ℝ)^d-2)*((4:ℝ)^d-3)))

/-- A single explicit family for each d≥3. Every two members satisfy the overlap bound under every point permutation. -/
theorem cubic_tower_packing (d : ℕ) (hd : 3≤d) :
    let q := 4^d
    let v := q^3+1
    ∃ F : Finset (Finset (Finset (Fin v))),
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card*10=v.choose 3) ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Equiv.Perm (Fin v),
        ((H∩relabel g K).card:ℝ)<relativeThreshold d*H.card) ∧
      2^(d*q^3)≤F.card := by
  let q : ℕ := 4^d
  let v := q^3+1
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hq : 6≤q := by have h := sixteen_le_power d hd;change 6≤4^d;omega
  obtain ⟨M⟩ := subline_model 2 2 d 3 (by decide) (by omega) (by decide) (by decide)
  change Model (Fin v) 3 5 (q+1) at M
  have km : 5≤q+1 := by omega
  have cap : (1+2*gapParameter d)*M.fraction≤1 := by
    have gap := gap_le_one d hd
    have hi := (density_bounds hq M).2
    have nonneg := gap_nonneg d
    have h := mul_le_mul_of_nonneg_left hi (by linarith : 0≤1+2*gapParameter d)
    linarith only [gap,h]
  obtain ⟨F,sep,bound⟩ := M.moving_family (gap_nonneg d) (gap_le_one d hd) cap (M.pattern_positive km) km
  let pay := (6*d+1)*v
  let keep := d*q^3
  have eb := (exp_le_exp.mpr (cubic_budget d hd M)).trans bound
  change exp (((keep+pay:ℕ):ℝ)*log 2) ≤ (F.card:ℝ)*(Fintype.card (Fin v)).factorial at eb
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),Fintype.card_fin] at eb
  have en : 2^(keep+pay)≤F.card*v.factorial := by exact_mod_cast eb
  have perm : v.factorial≤2^pay := cubic_permutation_cost d
  have full := en.trans (Nat.mul_le_mul_left F.card perm)
  rw [pow_add] at full
  refine ⟨F,?_,?_,Nat.le_of_mul_le_mul_right full (pow_pos (by decide : 0<2) _)⟩
  · intro H hH
    have design := (sep.1 H hH).1
    exact ⟨design,by simpa only [Fintype.card_fin,show (5:ℕ).choose 3=10 by decide] using design_size design⟩
  · intro H hH K hK ne g
    have area := sep.2 H hH K hK ne g
    obtain ⟨w,eq⟩ := (sep.1 H hH).2
    have size : H.card=M.master.card*M.pattern.card := eq ▸ M.size w
    have frac : M.fraction=2/(((4:ℝ)^d-2)*((4:ℝ)^d-3)) := by simpa [q] using moving_density (by omega : 4≤q) M
    rw [size,Nat.cast_mul,relativeThreshold,←frac]
    exact area

#print axioms cubic_tower_packing
end
end Erdos722.BlockRefinements
