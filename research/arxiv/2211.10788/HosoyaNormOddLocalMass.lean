import HosoyaInertGapFiniteProducts
import HosoyaOddWeightedSurvival

/-! The unrestricted first-failure mass and the odd order-gap mass
combine at one auxiliary prime. Both losses lie over the unit slope. -/
namespace Arxiv.«2211.10788».NormEuler
open Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments OddHosoyaAction NormOrderGaps
open PrimaryObstructions HosoyaCoindexFibres
open scoped Classical
noncomputable section

def localWeight (q R : ℕ) [Fact q.Prime] (M : Motion (q^(3*R))) : ℝ :=
  motionSurvival q (3*R) M-(if q%4=3 then 1-boxMotion q R M else 0)
def localLoss (q R : ℕ) : ℝ := truncMass q (3*R)+(if q%4=3 then boxMass q R else 0)

theorem ordinary_local {q : ℕ} [Fact q.Prime] (odd : Odd q) (A : PrimeAverage) (R : ℕ) :
    uniform (Motion (q^(3*R))) (localWeight q R)=1-localLoss q R := by
  have un : uniform (Motion (q^(3*R))) (1 : Motion (q^(3*R)) → ℝ)=1 := uniform_one _
  by_cases inert : q%4=3
  · have eq : localWeight q R=motionSurvival q (3*R)-(1-boxMotion q R) := by funext M;simp [localWeight,inert]
    rw [eq,map_sub,map_sub,un,motion_survival_mean A odd,box_motion_mean odd R A]
    simp [localLoss,inert];ring
  · have eq : localWeight q R=motionSurvival q (3*R) := by funext M;simp [localWeight,inert]
    rw [eq,motion_survival_mean A odd];simp [localLoss,inert]

theorem full_target_slope {n : ℕ} [NeZero n] (M : Motion n) (full : M.fixedCount true=n) : M.slope=1 :=
  ((full_source (⟨M.slope,M.target,0⟩ : Motion n)).mp full).1

theorem box_off_identity {q R : ℕ} [Fact q.Prime] (positive : 0<R) (M : Motion (q^(3*R)))
    (notone : unitAt (dvd_pow_self q (by omega : 3*R≠0)) M.slope≠1) : boxMotion q R M=1 := by
  unfold boxMotion boxWeight
  apply if_neg
  rintro ⟨i,cell⟩
  let k := top i.1 i.2
  have kp : 0<k := by unfold k top;omega
  have bound : k≤3*R := by have := i.1.isLt;have := i.2.isLt;unfold k top;omega
  let mid : q^k∣q^(3*R) := pow_dvd_pow q bound
  have full : (M.reduce mid).fixedCount true=q^k := by
    have hk : boundedIndex (3*R) k=⟨k,by omega⟩ := Fin.ext (min_eq_left bound)
    have eq := cell.2.2.1
    change (M.reduce (boxDvd q R (boundedIndex (3*R) k))).fixedCount true=q^k at eq
    rw [hk] at eq
    exact eq
  have a := full_target_slope _ full
  let lo : q∣q^k := dvd_pow_self q kp.ne'
  have trans := congrArg Motion.slope (Motion.reduce_trans mid lo M)
  apply notone
  change (M.reduce (lo.trans mid)).slope=1
  rw [←trans]
  change Units.map _ (M.reduce mid).slope=1
  rw [a,map_one]

theorem signed_local {q : ℕ} [Fact q.Prime] (odd : Odd q) (A : PrimeAverage) {R : ℕ} (pos : 0<R) :
    let d := dvd_pow_self q (by omega : 3*R≠0)
    uniform (Motion (q^(3*R))) (fun M => slopeChar d M*localWeight q R M)= -localLoss q R := by
  let d := dvd_pow_self q (by omega : 3*R≠0)
  have law : uniform (Motion (q^(3*R))) (fun M => slopeChar d M*motionSurvival q (3*R) M)= -truncMass q (3*R) := by
    exact (show ∀ z (hz : z≠0),uniform (Motion (q^z)) (fun M => slopeChar (dvd_pow_self q hz) M*motionSurvival q z M)=
      -truncMass q z from fun z hz => by cases z with
        | zero => contradiction
        | succ r => exact weighted_survival odd r A) _ (by omega)
  by_cases inert : q%4=3
  · have eq : (fun M => slopeChar d M*localWeight q R M)=
        (fun M => slopeChar d M*motionSurvival q (3*R) M)-(1-boxMotion q R) := by
      funext M
      simp only [Pi.sub_apply,Pi.one_apply]
      by_cases id : unitAt d M.slope=1
      · have one : slopeChar d M=1 := by simp [slopeChar,Layer.cycloChar,id]
        simp [localWeight,inert,one]
      · rw [localWeight,if_pos inert,box_off_identity pos M id];ring
    change uniform _ (fun M => slopeChar d M*localWeight q R M)=_
    have un : uniform (Motion (q^(3*R))) (1 : Motion (q^(3*R)) → ℝ)=1 := uniform_one _
    rw [eq,map_sub,map_sub,law,un,box_motion_mean odd R A]
    simp [localLoss,inert];ring
  · simpa [localWeight,localLoss,inert,d] using law

#print axioms ordinary_local
#print axioms signed_local
end
end Arxiv.«2211.10788».NormEuler
