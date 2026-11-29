import ThetaHardyPowerFunction
import ThetaRowReflection

/-! Pointwise reflection symmetry and the exact center of the signed Hardy power mark. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyPowerReflection
open ThetaHardyPowerFunction ThetaHardyPowerPeriods ThetaProfiniteUnits ThetaHardyPowerTail
open ThetaSignedExtremeSpectrum ThetaPeriodMeans

def opposite : G := ⟨fun _ => -1,by
  intro k
  apply Units.ext
  simp [ThetaProfiniteUnits.restrict,ZMod.unitsMap_def]⟩

def aTerm (d : ℝ) (z : ℕ × ℕ) := if primitive z ∧ z.2=1 then weight z^(1+d) else 0
def center (d : ℝ) := ∑' z, aTerm d z

lemma summable_term {d : ℝ} (hd : 0<d) (x : G) : Summable (fun z => term d z x) :=
  Summable.of_norm_bounded (summable_weights hd) (fun z => majorant d z x)

lemma summable_center {d : ℝ} (hd : 0<d) : Summable (aTerm d) := by
  apply Summable.of_norm_bounded (summable_weights hd)
  intro z
  unfold aTerm
  split_ifs <;> simp [Real.norm_of_nonneg (rpow_nonneg (weight_nonneg z) _),rpow_nonneg (weight_nonneg z) _]

lemma at_unit {u b : ℕ} (h : primitive (u,b)) (hb : 1<b) (v : (ZMod b)ˣ) :
    rowSign ((-v : (ZMod b)ˣ) : ZMod b).val (u,b) = -rowSign (v : ZMod b).val (u,b) := by
  let : NeZero b := ⟨by omega⟩
  have hv (w : (ZMod b)ˣ) : (w : ZMod b).val.Coprime b :=
    (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  have hw (w : (ZMod b)ˣ) : rowSign (w : ZMod b).val (u,b) = (ThetaRowCorrelations.wave (w : ZMod b).val b u : ℝ) := by
    unfold rowSign ThetaRowCorrelations.wave
    simp [show b≠1 by omega,hv w,h.1,h.2.1,h.2.2]
  simp only [hw,ThetaRowReflection.wave_neg_unit hb,Int.cast_neg]

lemma primitive_flip {z : ℕ × ℕ} (h : primitive z) (hb : z.2≠1) (x : G) :
    cylindrical z (opposite*x) = -cylindrical z x := by
  obtain ⟨u,b⟩ := z
  have hodd := h.2.1
  have hpos : 0<b := by change b%2=1 at hodd;omega
  let : NeZero b := ⟨hpos.ne'⟩
  let : NeZero b.factorial := ⟨(Nat.factorial_pos _).ne'⟩
  let hdiv := Nat.dvd_factorial hpos (le_refl b)
  let w := projection b x
  let v := ZMod.unitsMap hdiv w
  have hv (w' : U b) : rowSign ((ZMod.unitsMap hdiv w' : (ZMod b)ˣ) : ZMod b).val (u,b)
      =rowSign (w' : ZMod b.factorial).val (u,b) := by
    have ht : ((ZMod.unitsMap hdiv w' : (ZMod b)ˣ) : ZMod b).val=(w' : ZMod b.factorial).val%b := by
      rw [ZMod.unitsMap_val,← ZMod.natCast_zmod_val (w' : ZMod b.factorial),ZMod.cast_natCast hdiv,
        ZMod.val_natCast,ZMod.natCast_zmod_val]
    rw [ht]
    exact local_period (u,b) _
  have hneg : ZMod.unitsMap hdiv (-w) = -v := by
    apply Units.ext
    simp [v,ZMod.unitsMap_def]
  have hproj : projection b (opposite*x) = -w := by
    rw [map_mul];change (-1 : U b)*w = -w;simp
  unfold cylindrical cylinder
  change rowSign ((projection b (opposite*x) : ZMod b.factorial).val) (u,b)= -rowSign (w : ZMod b.factorial).val (u,b)
  rw [hproj,← hv (-w),← hv w,hneg]
  exact at_unit h (by change b≠1 at hb;omega) v

theorem reflect {d : ℝ} (hd : 0<d) (x : G) :
    mark d (opposite*x)=2*center d-mark d x := by
  apply eq_sub_of_add_eq
  unfold mark center
  rw [← (summable_term hd (opposite*x)).tsum_add (summable_term hd x),← tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases h : primitive z
  · by_cases hb : z.2=1
    · have hone (y : G) : cylindrical z y=1 := by simp [cylindrical,cylinder,rowSign,hb]
      simp only [term,aTerm,h,hb,if_true,true_and,hone,one_mul]
      ring
    · simp only [term,aTerm,h,hb,if_true,and_false,if_false,mul_zero,primitive_flip h hb]
      ring
  · simp [term,aTerm,h]

theorem center_odd {d : ℝ} (hd : 0<d) :
    center d=∑' u : ℕ, if u%2=1 then (1/(u : ℝ))^(1+d) else 0 := by
  unfold center
  rw [(summable_center hd).tsum_prod]
  apply tsum_congr
  intro u
  rw [tsum_eq_single 1]
  · simp [aTerm,primitive,weight]
  · intro b hb
    simp [aTerm,hb]

#print axioms reflect
#print axioms center_odd
end Arxiv.«2501.03234».ThetaHardyPowerReflection
