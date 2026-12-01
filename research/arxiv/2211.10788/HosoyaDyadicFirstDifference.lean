import HosoyaMotionTowerAgreement
import HosoyaEvenMotionImage

/-! The split dyadic fibre and its two surviving motions at depth two. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem fourDiv (r : ℕ) : 4∣2^(r+2) := pow_dvd_pow 2 (by omega : 2≤r+2)
def gateFour (M : Motion 4) : Prop := M.slope=1 ∧ Motion.offsetParity (by decide : 2∣4) M=0
def bitGate (r : ℕ) (M : Motion (2^(r+2))) : Prop := gateFour (M.reduce (fourDiv r))
def dyadicScore (r : ℕ) (M : Motion (2^(r+2))) : ℝ :=
  if bitGate r M then motionAgreement 2 (r+2) M else 0

theorem bitGate_reduction (r : ℕ) (M : Motion (2^(r+3))) :
    bitGate r (M.reduce (Motion.stepDvd 2 (r+2))) ↔ bitGate (r+1) M := by
  simp only [bitGate,Motion.reduce_trans]

theorem bitGate_exchange (r : ℕ) (M : Motion (2^(r+2))) :
    bitGate r (exchange _ M) ↔ bitGate r M := by
  change (_=1 ∧ (_,_)=(0:ZMod 2 × ZMod 2)) ↔ (_=1 ∧ (_,_)=(0:ZMod 2 × ZMod 2))
  simp only [Prod.ext_iff]
  exact and_congr_right fun _ => and_comm

private theorem reduce_value {n d e : ℕ} (h : d∣n) (k : e∣d) (x : ZMod n) :
    ZMod.castHom k (ZMod e) (ZMod.castHom h (ZMod d) x)=ZMod.castHom (k.trans h) (ZMod e) x :=
  RingHom.congr_fun (show (ZMod.castHom k (ZMod e)).comp (ZMod.castHom h (ZMod d))=ZMod.castHom (k.trans h) (ZMod e) from Subsingleton.elim _ _) x

theorem fresh_inside (r : ℕ) {M : Motion (2^(r+3))} (fresh : Motion.fresh (r+2) M) :
    bitGate (r+1) M := by
  obtain ⟨sl,src,_,tar⟩ := (Motion.fresh_iff M).mp fresh
  have d2 : 2∣2^(r+2) := dvd_pow_self 2 (by omega)
  have small := congrArg (ZMod.castHom d2 (ZMod 2)) tar
  rw [reduce_value,map_zero] at small
  refine ⟨?_,Prod.ext ?_ ?_⟩
  · change Units.map _ M.slope=1
    rw [sl,map_one]
  · change ZMod.castHom _ (ZMod 2) (ZMod.castHom _ (ZMod 4) M.source)=0
    rw [src,map_zero,map_zero]
  · change ZMod.castHom _ (ZMod 2) (ZMod.castHom _ (ZMod 4) M.target)=0
    rwa [reduce_value]

private def baseTest (M : Motion 4) : Prop := gateFour M ∧
  ∀ i : Fin 2, (0<(M.reduce (level_dvd 2 i)).fixedCount false ↔ 0<(M.reduce (level_dvd 2 i)).fixedCount true)

private theorem base_cases : ∀ M : Motion 4, baseTest M ↔ M=⟨1,0,0⟩ ∨ M=⟨1,2,2⟩ := by
  have pt {d : ℕ} [NeZero d] (S : Motion d) (b : Bool) : 0 < S.fixedCount b ↔ ∃ i, S.apply b i=i := by
    simp [Motion.fixedCount,Finset.card_pos,Finset.filter_nonempty_iff]
  rintro ⟨u,x,y⟩
  simp only [baseTest,gateFour,Motion.offsetParity,pt]
  revert u x y
  decide +kernel

theorem dyadic_base : uniform (Motion 4) (dyadicScore 0)=1/16 := by
  have id (M : Motion 4) : M.reduce (fourDiv 0)=M := by apply Motion.ext <;> simp [Motion.reduce]
  have score (M : Motion 4) : dyadicScore 0 M=(if M=⟨1,0,0⟩ then 1 else 0)+(if M=⟨1,2,2⟩ then 1 else 0) := by
    have merge : dyadicScore 0 M = if baseTest M then 1 else 0 := by
      by_cases gate : gateFour M <;> simp [dyadicScore,bitGate,id,motionAgreement,agreement,baseTest,gate]
    rw [merge,base_cases]
    have distinct : (⟨1,0,0⟩:Motion 4)≠⟨1,2,2⟩ := by decide
    split_ifs <;> norm_num <;> grind
  change (∑ M,dyadicScore 0 M)/(Fintype.card (Motion 4):ℝ)=_
  simp_rw [score]
  rw [sum_add_distrib]
  have card : Fintype.card (Motion 4)=32 := by rw [Fintype.card_congr Motion.coordinates];decide
  simp [card]
  norm_num

#print axioms fresh_inside
#print axioms dyadic_base
end
end Arxiv.«2211.10788».AlmostPrimeSupport
