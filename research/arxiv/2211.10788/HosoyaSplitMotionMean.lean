import HosoyaEvenMotionImage

/-! Removing the index-four affine image from split-slope Frobenius averages. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Erdos478 Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] [NumberField K] [IsGalois ℚ K]
variable {m : ℕ} [NeZero (2*m)] (L : Layer K (2*m)) (dv : 220∣2*m)

private abbrev Bits := ZMod 2 × ZMod 2
private def shift (m : ℕ) (b : Bits) : Motion (2*m) := ⟨1,(b.1.val:ℕ),(b.2.val:ℕ)⟩

omit [NeZero (2*m)] in
private theorem shift_bits (b : Bits) : Motion.offsetParity (dvd_mul_right 2 m) (shift m b)=b := by
  apply Prod.ext <;> simp [Motion.offsetParity,shift]

include dv in
private theorem parametrizes : Function.Bijective
    (fun q : L.action.range × Bits => shift m q.2 * q.1.val) := by
  let P := Motion.offsetParity (dvd_mul_right 2 m)
  have par (r : L.action.range) (b : Bits) : P (shift m b*r.val)=b+P r.val :=
    (Motion.parity_mul ..).trans (by rw [shift_bits])
  constructor
  · rintro ⟨r,b⟩ ⟨s,c⟩ same
    have prod : shift m b*r.val=shift m c*s.val := same
    have sl : r.val.slope=s.val.slope := by simpa [shift] using congrArg Motion.slope prod
    have pe : P r.val=P s.val := (L.same_slope_mem dv s.prop sl).mp r.prop
    have bq : b=c := add_right_cancel (by simpa only [←pe] using (par r b).symm.trans ((congrArg P prod).trans (par s c)))
    subst c
    exact Prod.ext (Subtype.ext (mul_left_cancel prod)) rfl
  · intro M
    obtain ⟨g,sg⟩ := L.all_slopes M.slope
    let S := L.action g
    let b := P M-P S
    let T := (shift m b)⁻¹*M
    have st : T.slope=S.slope := by simp [T,S,shift,sg]
    have pt : P T=P S := by
      change Motion.offsetParity _ ((shift m b)⁻¹*M)=_
      rw [Motion.parity_mul,Motion.parity_inv,shift_bits]
      change -(P M-P S)+P M=P S
      abel
    have mem := (L.same_slope_mem dv (show S∈L.action.range from ⟨g,rfl⟩) st).mpr pt
    exact ⟨(⟨T,mem⟩,b),mul_inv_cancel_left _ _⟩

include dv in
theorem Layer.split_motion_mean (w : Motion (2*m) → ℝ) :
    let Good := splitSlope ((by decide : 4∣220).trans dv) ((by decide : 5∣220).trans dv)
      ((by decide : 11∣220).trans dv)
    let P := Motion.offsetParity (dvd_mul_right 2 m)
    uniform (Aut K) (fun g => if Good (L.action g).slope then w (L.action g) else 0) =
      4*uniform (Motion (2*m)) (fun M => if Good M.slope ∧ P M=0 then w M else 0) := by
  intro Good P
  let R := L.action.range
  let W (r : R) : ℝ := if Good r.val.slope then w r.val else 0
  let V (M : Motion (2*m)) : ℝ := if Good M.slope ∧ P M=0 then w M else 0
  have red := LowGapAction.quotient_mean L.action.rangeRestrict L.action.rangeRestrict_surjective W
  change uniform (Aut K) (fun g => W (L.action.rangeRestrict g))=4*uniform _ V
  rw [red]
  let E : R × Bits ≃ Motion (2*m) := Equiv.ofBijective _ (parametrizes L dv)
  have row (r : R) (b : Bits) : V (E (r,b))=(if b=0 then W r else 0) := by
    change V (shift m b*r.val)=_
    have sl : (shift m b*r.val).slope=r.val.slope := one_mul _
    by_cases good : Good r.val.slope
    · have z : P r.val=0 := (L.split_mem dv good).mp r.prop
      have par : P (shift m b*r.val)=b := by
        change Motion.offsetParity _ (_ * _)=_
        rw [Motion.parity_mul,shift_bits,show Motion.offsetParity _ r.val=0 from z,add_zero]
      by_cases b0 : b=0
      · subst b
        have id : shift m (0:Bits)=1 := by apply Motion.ext <;> simp [shift]
        simp [V,W,id,z,good]
      · simp [V,W,sl,good,par,b0]
    · simp [V,W,sl,good]
  have sums : (∑ M,V M)=∑ r : R,W r := by
    rw [←Equiv.sum_comp E V,Fintype.sum_prod_type]
    simp_rw [row]
    simp
  have c : Fintype.card (Motion (2*m))=Fintype.card R*4 := by
    rw [←Fintype.card_congr E,Fintype.card_prod]
    rfl
  change (∑ r : R,W r)/(Fintype.card R:ℝ)=4*((∑ M,V M)/(Fintype.card (Motion (2*m)):ℝ))
  rw [sums,c,Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms Layer.split_motion_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
