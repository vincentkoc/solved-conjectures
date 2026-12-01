import HosoyaDyadicFirstDifference

/-! Exact and limiting agreement mass on the split dyadic fibre. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset Filter Topology OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem dyadic_mean_step (r : ℕ) :
    uniform (Motion (2^(r+3))) (dyadicScore (r+1))=uniform (Motion (2^(r+2))) (dyadicScore r)-
      2*((1/(2:ℝ)^2)*(1/(2:ℝ)^3)^(r+2)) := by
  let low (M : Motion (2^(r+3))) := M.reduce (Motion.stepDvd 2 (r+2))
  let H (M : Motion (2^(r+3))) : ℝ := if Motion.fresh (r+2) M then 1 else 0
  let V (M : Motion (2^(r+3))) := dyadicScore r (low M)
  have next : dyadicScore (r+1)=V-H-(fun M => H (exchange _ M)) := by
    funext M
    change dyadicScore (r+1) M=dyadicScore r (low M)-H M-H (exchange _ M)
    have red := bitGate_reduction r M
    change bitGate r (low M) ↔ bitGate (r+1) M at red
    by_cases yes : bitGate (r+1) M
    · simp only [dyadicScore,if_pos yes,if_pos (red.mpr yes)]
      exact agreement_step (by omega : 0 < r+2) M
    · have no : ¬Motion.fresh (r+2) M := fun h => yes (fresh_inside r h)
      have rev : ¬Motion.fresh (r+2) (exchange _ M) :=
        fun h => yes ((bitGate_exchange _ M).mp (fresh_inside r h))
      simp [dyadicScore,H,yes,mt red.mp yes,no,rev]
  have previous : uniform _ V=uniform _ (dyadicScore r) := reduction_mean _ _
  have rev : uniform _ (fun M => H (exchange _ M))=uniform _ H := by
    change (∑ M,H (exchange _ M))/_=(∑ M,H M)/_
    rw [Equiv.sum_comp]
  have val : uniform _ H=_ := Motion.first_mass (l:=2) (r+2)
  rw [next,map_sub,map_sub,previous,rev,val]
  ring

theorem dyadic_mean (r : ℕ) :
    uniform (Motion (2^(r+2))) (dyadicScore r)=(1-2*truncMass 2 (r+1))/8 := by
  induction r with
  | zero =>
    change uniform (Motion 4) (dyadicScore 0)=(1-2*truncMass 2 1)/8
    rw [dyadic_base]
    norm_num [truncMass,fullMass]
  | succ r ih =>
    rw [dyadic_mean_step,ih]
    unfold truncMass fullMass
    push_cast
    simp only [pow_succ]
    ring

theorem dyadic_limit : Tendsto (fun r => uniform (Motion (2^(r+2))) (dyadicScore r)) atTop (𝓝 (3/56:ℝ)) := by
  simp_rw [dyadic_mean]
  have mass := (truncMass_tendsto (by decide : Nat.Prime 2)).comp (tendsto_add_atTop_nat 1)
  have z := ((tendsto_const_nhds (x:=(1:ℝ))).sub (mass.const_mul 2)).div_const 8
  have val : (1-2*fullMass 2)/8=(3/56:ℝ) := by norm_num [fullMass]
  rw [←val]
  exact z

#print axioms dyadic_mean
#print axioms dyadic_limit
end
end Arxiv.«2211.10788».AlmostPrimeSupport
