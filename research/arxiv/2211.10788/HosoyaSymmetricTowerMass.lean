import HosoyaOddLocalSurvival
import HosoyaOddCoprimeMotions

/-! The two possible directions of a discrepancy in a prime-power tower are disjoint. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset OddHosoyaAction PrimaryObstructions Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def exchange (n : ℕ) : Motion n ≃ Motion n where
  toFun M := ⟨M.slope,M.target,M.source⟩
  invFun M := ⟨M.slope,M.target,M.source⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exchange_fixed {n d : ℕ} [NeZero d] (h : d∣n) (M : Motion n) (b : Bool) :
    (((exchange n M).reduce h).fixedCount b) = ((M.reduce h).fixedCount (!b)) := by
  cases b <;> rfl

private theorem fixed_descends {n d : ℕ} [NeZero n] [NeZero d] (h : d∣n) (M : Motion n)
    (b : Bool) (pos : 0 < M.fixedCount b) : 0 < (M.reduce h).fixedCount b := by
  simp only [Motion.fixedCount,card_pos,filter_nonempty_iff,mem_univ,true_and] at pos ⊢
  obtain ⟨i,hi⟩ := pos
  exact ⟨ZMod.castHom h (ZMod d) i,by rw [Motion.reduce_apply,hi]⟩

def agreement {r : ℕ} (v : Fin r × Bool → ℕ) : ℝ :=
  if ∀ i, (0<v (i,false) ↔ 0<v (i,true)) then 1 else 0

def motionAgreement (l : ℕ) [NeZero l] (r : ℕ) (M : Motion (l^r)) :=
  agreement (fun i : Fin r × Bool => (M.reduce (level_dvd l i.1)).fixedCount i.2)

theorem agreement_score {l : ℕ} [NeZero l] (r : ℕ) (M : Motion (l^r)) :
    motionAgreement l r M=motionSurvival l r M+motionSurvival l r (exchange _ M)-1 := by
  let v := fun i : Fin r => fun b : Bool => (M.reduce (level_dvd l i)).fixedCount b
  have down {i j : Fin r} (le : i≤j) (b : Bool) (hj : 0<v j b) : 0<v i b := by
    have dv : levelAt l i ∣ levelAt l j := pow_dvd_pow _ (by exact Nat.succ_le_succ le)
    simpa only [v,Motion.reduce_trans] using fixed_descends dv (M.reduce (level_dvd l j)) b hj
  have disjoint (a : ∃ i, 0<v i false ∧ v i true=0) (b : ∃ i, 0<v i true ∧ v i false=0) : False := by
    obtain ⟨i,ip,iz⟩ := a
    obtain ⟨j,jp,jz⟩ := b
    rcases le_total i j with le|le
    · exact (down le true jp).ne' iz
    · exact (down le false ip).ne' jz
  unfold motionAgreement motionSurvival agreement survives
  simp only [exchange_fixed,Bool.not_false,Bool.not_true]
  change (if ∀ i, (0<v i false ↔ 0<v i true) then (1:ℝ) else 0) =
    (if ∃ i, 0<v i false ∧ v i true=0 then 0 else 1)+
      (if ∃ i, 0<v i true ∧ v i false=0 then 0 else 1)-1
  have agree : (∀ i, (0<v i false ↔ 0<v i true)) ↔
      (¬∃ i, 0<v i false ∧ v i true=0) ∧ (¬∃ i, 0<v i true ∧ v i false=0) := by
    constructor
    · intro h
      exact ⟨fun ⟨i,ip,iz⟩ => ((h i).mp ip).ne' iz,fun ⟨i,ip,iz⟩ => ((h i).mpr ip).ne' iz⟩
    · rintro ⟨a,b⟩ i
      exact ⟨fun hi => by by_contra! no; exact a ⟨i,hi,by omega⟩,
        fun hi => by by_contra! no; exact b ⟨i,hi,by omega⟩⟩
  by_cases a : ∃ i, 0<v i false ∧ v i true=0
  · have b := fun h => disjoint a h
    have e := fun h => (agree.mp h).1 a
    rw [if_neg e,if_pos a,if_neg b];norm_num
  · by_cases b : ∃ i, 0<v i true ∧ v i false=0
    · have e := fun h => (agree.mp h).2 b
      rw [if_neg e,if_neg a,if_pos b];norm_num
    · have e := agree.mpr ⟨a,b⟩
      rw [if_pos e,if_neg a,if_neg b];norm_num

theorem symmetric_tower_mean (A : PrimeAverage) {l : ℕ} [Fact l.Prime] (odd : Odd l) (r : ℕ) :
    uniform (Motion (l^r)) (motionAgreement l r) = 1-2*truncMass l r := by
  have sumEq : (∑ M : Motion (l^r),motionSurvival l r (exchange _ M)) =
      ∑ M : Motion (l^r),motionSurvival l r M := Equiv.sum_comp (exchange _) _
  have card : (Fintype.card (Motion (l^r)):ℝ) ≠ 0 := by positivity
  have prev := motion_survival_mean A odd r
  change (∑ M,motionSurvival l r M)/(Fintype.card (Motion (l^r)):ℝ)=_ at prev
  change (∑ M,motionAgreement l r M)/(Fintype.card (Motion (l^r)):ℝ)=_
  simp_rw [agreement_score]
  rw [sum_sub_distrib,sum_add_distrib,sumEq]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  field_simp [card] at prev ⊢
  linarith

#print axioms exchange_fixed
#print axioms symmetric_tower_mean
end
end Arxiv.«2211.10788».AlmostPrimeSupport
