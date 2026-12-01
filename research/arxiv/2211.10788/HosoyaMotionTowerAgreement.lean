import HosoyaSymmetricTowerMass
import HosoyaOddPrimePowerCounts
import Mathlib.Data.ZMod.Units

/-! First discrepancies telescope in any prime-power tower of affine motions. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset OddHosoyaAction Erdos478 Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem reduction_mean {n d : ℕ} [NeZero n] [NeZero d] (h : d∣n) (w : Motion d → ℝ) :
    uniform (Motion n) (fun M => w (M.reduce h))=uniform (Motion d) w := by
  let f : Motion n →* Motion d := {
    toFun := Motion.reduce h
    map_one' := by apply Motion.ext <;> simp [Motion.reduce]
    map_mul' := fun a b => by apply Motion.ext <;> simp [Motion.reduce,map_add,map_mul] }
  have onto : Function.Surjective f := by
    rintro ⟨u,x,y⟩
    obtain ⟨a,ha⟩ := ZMod.unitsMap_surjective h u
    obtain ⟨b,hb⟩ := ZMod.castHom_surjective h x
    obtain ⟨c,hc⟩ := ZMod.castHom_surjective h y
    exact ⟨⟨a,b,c⟩,Motion.ext ha hb hc⟩
  exact LowGapAction.quotient_mean f onto w

private theorem point_down {n d : ℕ} [NeZero n] [NeZero d] (h : d∣n) (M : Motion n) (b : Bool)
    (pos : 0 < M.fixedCount b) : 0 < (M.reduce h).fixedCount b := by
  simp only [Motion.fixedCount,card_pos,filter_nonempty_iff,mem_univ,true_and] at pos ⊢
  obtain ⟨i,hi⟩ := pos
  exact ⟨ZMod.castHom h (ZMod d) i,by rw [Motion.reduce_apply,hi]⟩

private theorem reduce_self {n : ℕ} (M : Motion n) : M.reduce (dvd_refl _)=M := by
  apply Motion.ext <;> simp [Motion.reduce]

variable {l : ℕ} [Fact l.Prime]

private def agrees (r : ℕ) (M : Motion (l^r)) : Prop :=
  ∀ e (_he : 0 < e) (le : e≤r),
    let low := M.reduce (pow_dvd_pow l le)
    (0<low.fixedCount false ↔ 0<low.fixedCount true)

private theorem score_agrees (r : ℕ) (M : Motion (l^r)) :
    motionAgreement l r M=(if agrees r M then 1 else 0) := by
  unfold motionAgreement agreement
  congr 1
  apply propext
  constructor
  · intro h e pos le
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact h ⟨i,le⟩
  · intro h i
    exact h (i.val+1) (Nat.succ_pos _) i.isLt

theorem agreement_step {r : ℕ} (hr : 0 < r) (M : Motion (l^(r+1))) :
    let low := M.reduce (Motion.stepDvd l r)
    motionAgreement l (r+1) M=motionAgreement l r low-
      (if Motion.fresh r M then 1 else 0)-(if Motion.fresh r (exchange _ M) then 1 else 0) := by
  intro low
  let P := fun b => 0 < M.fixedCount b
  let Q := fun b => 0 < low.fixedCount b
  have down (b : Bool) : P b → Q b := point_down _ M b
  have top : agrees (r+1) M ↔ agrees r low ∧ (P false ↔ P true) := by
    constructor
    · intro h
      refine ⟨fun e he le => ?_,?_⟩
      · simpa only [low,Motion.reduce_trans] using h e he (Nat.le_succ_of_le le)
      · simpa only [reduce_self] using h (r+1) (Nat.succ_pos _) le_rfl
    · rintro ⟨old,last⟩ e he le
      rcases Nat.lt_or_eq_of_le le with lt|eq
      · simpa only [low,Motion.reduce_trans] using old e he (Nat.le_of_lt_succ lt)
      · subst e
        simpa only [reduce_self] using last
  have prev (old : agrees r low) : Q false ↔ Q true := by simpa only [reduce_self] using old r hr le_rfl
  have both (a : Q false) (b : Q true) : agrees r low :=
    fun _ _ _ => ⟨fun _ => point_down _ low true b,fun _ => point_down _ low false a⟩
  have fresh : Motion.fresh r M ↔ P false ∧ ¬P true ∧ Q true := by
    simp only [Motion.fresh,P,Q,low,not_lt,Nat.le_zero]
  have rev : Motion.fresh r (exchange _ M) ↔ P true ∧ ¬P false ∧ Q false := by
    change (0<M.fixedCount true ∧ M.fixedCount false=0 ∧ 0<low.fixedCount false) ↔ _
    simp only [P,Q,not_lt,Nat.le_zero]
  rw [score_agrees,score_agrees,top,fresh,rev]
  by_cases pf : P false <;> by_cases pt : P true <;> by_cases qf : Q false <;> by_cases qt : Q true <;>
    by_cases old : agrees r low <;> simp_all

#print axioms reduction_mean
#print axioms agreement_step
end
end Arxiv.«2211.10788».AlmostPrimeSupport
