import HosoyaEvenLayerTranslations
import HosoyaSplitSlopeParity

/-! Characterization of translation parity in every fibre over a fixed slope. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Erdos478.FrobeniusCounts
noncomputable section
namespace Motion

def offsetParity {n : ℕ} (h : 2∣n) (M : Motion n) : ZMod 2 × ZMod 2 :=
  (ZMod.castHom h (ZMod 2) M.source,ZMod.castHom h (ZMod 2) M.target)

theorem parity_mul {n : ℕ} (h : 2∣n) (U V : Motion n) :
    offsetParity h (U*V)=offsetParity h U+offsetParity h V := by
  have tr : ∀ a : (ZMod 2)ˣ, a=1 := by decide
  have mul : ZMod.castHom h (ZMod 2) U.slope.val=1 := congrArg Units.val (tr (unitAt h U.slope))
  apply Prod.ext <;> simp [offsetParity,map_add,map_mul,mul]

theorem parity_inv {n : ℕ} (h : 2∣n) (U : Motion n) : offsetParity h U⁻¹= -offsetParity h U := by
  apply eq_neg_of_add_eq_zero_left
  rw [←parity_mul,inv_mul_cancel]
  simp [offsetParity]

theorem even_offset {n : ℕ} [NeZero n] (h : 2∣n) {x : ZMod n}
    (zero : ZMod.castHom h (ZMod 2) x=0) : ∃ i : ZMod n, x=2*i := by
  have dv : 2∣x.val := (ZMod.natCast_eq_zero_iff ..).mp
    (by simpa only [ZMod.castHom_apply,ZMod.cast_eq_val] using zero)
  change (2:ZMod n)∣x
  simpa only [Nat.cast_ofNat,ZMod.natCast_zmod_val] using Nat.cast_dvd_cast (α:=ZMod n) dv
end Motion

variable {K : Type*} [Field K] [Algebra ℚ K] [NumberField K] [IsGalois ℚ K]
variable {m : ℕ} [NeZero (2*m)] (L : Layer K (2*m)) (dv : 220∣2*m)

private theorem at_level {d m : ℕ} (hd : d∣220) (h : 220∣2*m) : d∣2*m := hd.trans h

include dv in
theorem Layer.translation_mem {T : Motion (2*m)} (s : T.slope=1) :
    T∈L.action.range ↔ Motion.offsetParity (dvd_mul_right 2 m) T=0 := by
  let h2 := dvd_mul_right 2 m
  let h4 := at_level (by decide : 4∣220) dv
  let h5 := at_level (by decide : 5∣220) dv
  let h11 := at_level (by decide : 11∣220) dv
  constructor
  · rintro ⟨g,rfl⟩
    have pair := L.split_offsets h4 h5 h11 g (s ▸ splitSlope_one h4 h5 h11)
    exact Prod.ext pair.1 pair.2
  · intro h
    obtain ⟨i,hi⟩ := Motion.even_offset h2 (congrArg Prod.fst h)
    obtain ⟨j,hj⟩ := Motion.even_offset h2 (congrArg Prod.snd h)
    have pos := NeZero.pos (2*m)
    obtain ⟨g,hg⟩ := L.even_translations (by omega) (at_level (by decide : 44∣220) dv) i j
    exact ⟨g,hg.trans (Motion.ext s.symm hi.symm hj.symm)⟩

include dv in
theorem Layer.same_slope_mem {S T : Motion (2*m)} (mem : S∈L.action.range) (eq : T.slope=S.slope) :
    T∈L.action.range ↔ Motion.offsetParity (dvd_mul_right 2 m) T=Motion.offsetParity (dvd_mul_right 2 m) S := by
  have slope : (T*S⁻¹).slope=1 := by simp [eq]
  have iff := L.translation_mem dv slope
  rw [Motion.parity_mul,Motion.parity_inv,←sub_eq_add_neg,sub_eq_zero] at iff
  constructor
  · intro ht
    exact iff.mp (L.action.range.mul_mem ht (L.action.range.inv_mem mem))
  · intro h
    simpa [mul_assoc] using L.action.range.mul_mem (iff.mpr h) mem

theorem Layer.split_mem {T : Motion (2*m)} (good : splitSlope (at_level (by decide : 4∣220) dv)
    (at_level (by decide : 5∣220) dv) (at_level (by decide : 11∣220) dv) T.slope) :
    T∈L.action.range ↔ Motion.offsetParity (dvd_mul_right 2 m) T=0 := by
  obtain ⟨g,hg⟩ := L.all_slopes T.slope
  have pair := L.split_offsets _ _ _ g (hg ▸ good)
  have zero : Motion.offsetParity (dvd_mul_right 2 m) (L.action g)=0 := Prod.ext pair.1 pair.2
  rw [L.same_slope_mem dv (show L.action g∈L.action.range from ⟨g,rfl⟩) hg.symm,zero]

#print axioms Layer.same_slope_mem
#print axioms Layer.split_mem
end
end Arxiv.«2211.10788».OddHosoyaAction
