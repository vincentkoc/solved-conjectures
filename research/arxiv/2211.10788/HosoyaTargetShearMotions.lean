import HosoyaEvenMotionImage
import HosoyaProgressionFixedCounts

/-! An affine change of the index phase preserves the finite Galois image
when the multiplier is a unit and the translation is even. -/
namespace Arxiv.«2211.10788».AffineIndexSymmetry
open Erdos478 OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def changePhase {n : ℕ} (u : (ZMod n)ˣ) (b : ZMod n) : Equiv.Perm (Motion n) where
  toFun M := ⟨M.slope,M.source,u.val*M.target+b*M.source⟩
  invFun M := ⟨M.slope,M.source,↑u⁻¹*(M.target-b*M.source)⟩
  left_inv M := by
    apply Motion.ext
    · rfl
    · rfl
    · change ↑u⁻¹*(u.val*M.target+b*M.source-b*M.source)=M.target
      simp [←mul_assoc]
  right_inv M := by
    apply Motion.ext
    · rfl
    · rfl
    · change u.val*(↑u⁻¹*(M.target-b*M.source))+b*M.source=M.target
      simp [←mul_assoc]

theorem unchanged_parity {n : ℕ} (two : 2∣n) (u : (ZMod n)ˣ) (b : ZMod n) (M : Motion n) :
    Motion.offsetParity two (changePhase u (2*b) M)=Motion.offsetParity two M := by
  let f := ZMod.castHom two (ZMod 2)
  have trivial : ∀ a : (ZMod 2)ˣ,a=1 := by decide
  have one : f u.val=1 := congrArg Units.val (trivial (unitAt two u))
  apply Prod.ext
  · rfl
  change f (u.val*M.target+(2*b)*M.source)=f M.target
  rw [map_add,map_mul,one,one_mul,map_mul,map_mul,map_ofNat,show (2:ZMod 2)=0 by decide]
  simp

variable {K : Type*} [Field K] [Algebra ℚ K] [NumberField K] [IsGalois ℚ K]
variable {m : ℕ} [NeZero (2*m)] (L : Layer K (2*m)) (level : 220∣2*m)

include level

theorem in_image_iff (u : (ZMod (2*m))ˣ) (b : ZMod (2*m)) (M : Motion (2*m)) :
    changePhase u (2*b) M∈L.action.range ↔ M∈L.action.range := by
  obtain ⟨g,sg⟩ := L.all_slopes M.slope
  have src : L.action g∈L.action.range := ⟨g,rfl⟩
  rw [L.same_slope_mem level src (show (changePhase u (2*b) M).slope=(L.action g).slope from sg.symm),
    L.same_slope_mem level src sg.symm,unchanged_parity]

theorem image_mean (u : (ZMod (2*m))ˣ) (b : ZMod (2*m)) (w : Motion (2*m) → ℝ) :
    uniform (Aut K) (fun g => w (changePhase u (2*b) (L.action g))) =
    uniform (Aut K) (fun g => w (L.action g)) := by
  let R := L.action.range
  let f := changePhase u (2*b)
  let e : Equiv.Perm R := f.subtypePerm (in_image_iff L level u b)
  let W := fun x : R => w x.val
  let A := L.action.rangeRestrict
  have a := LowGapAction.quotient_mean A L.action.rangeRestrict_surjective (fun x => W (e x))
  have c := LowGapAction.quotient_mean A L.action.rangeRestrict_surjective W
  apply a.trans
  apply Eq.trans _ c.symm
  change (∑ x : R,W (e x))/(Fintype.card R:ℝ)=(∑ x : R,W x)/(Fintype.card R:ℝ)
  rw [Equiv.sum_comp]

#print axioms in_image_iff
#print axioms image_mean
end
end Arxiv.«2211.10788».AffineIndexSymmetry
