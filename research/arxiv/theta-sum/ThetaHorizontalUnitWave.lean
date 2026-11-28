import ThetaHorizontalFourthMoment
import ThetaAdditiveReciprocity

/-! The canonical horizontal reciprocal sum on a reduced class is one additive Fourier wave. -/
namespace Arxiv.«2501.03234».ThetaHorizontalUnitWave
open Finset ThetaHorizontalCollisions ThetaHorizontalFourthMoment ThetaAdditiveReciprocity
noncomputable section
variable {L : ℕ} [NeZero L]

theorem lift_char {D : ℕ} [NeZero D] (hd : D∣L) (j : ℕ) (t : ZMod L) :
    ZMod.stdAddChar (((j*(L/D):ℕ):ZMod L)*t)=ZMod.stdAddChar ((j:ZMod D)*ZMod.castHom hd (ZMod D) t) := by
  conv_lhs => rw [←ZMod.natCast_zmod_val t,←Nat.cast_mul]
  conv_rhs => rw [←ZMod.natCast_zmod_val t,map_natCast,←Nat.cast_mul]
  simp only [ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
  apply congrArg Complex.exp
  push_cast
  have hh : ((L/D:ℕ):ℂ)*(D:ℂ)=L := by exact_mod_cast Nat.div_mul_cancel hd
  have hL : (L:ℂ)≠0 := by exact_mod_cast NeZero.ne L
  have hD : (D:ℂ)≠0 := by exact_mod_cast NeZero.ne D
  field_simp
  linear_combination ((j:ℂ)*t.val)*hh

def parameter (u : (ZMod L)ˣ) : ZMod L := -(↑(u⁻¹):(ZMod L))

omit [NeZero L] in
theorem injective : Function.Injective (parameter (L:=L)) := by
  intro x y h
  apply inv_injective
  exact Units.val_inj.mp (neg_injective h)

theorem row_eq (d j : ℕ) (hd : 4*(d+1)∣L) (u : (ZMod L)ˣ) :
    row ((u:ZMod L).val) d (j:ℤ)=ZMod.stdAddChar ((freq L j (d+1):ZMod L)*parameter u) := by
  let D := 4*(d+1)
  let : NeZero D := ⟨by dsimp [D];omega⟩
  rw [freq,lift_char hd]
  let v := ZMod.unitsMap hd u
  have hv : ((u:ZMod L).val:ZMod D)=(v:ZMod D) := by
    calc
      _ = (ZMod.castHom hd (ZMod D)) ((u:ZMod L).val:ZMod L) := (map_natCast _ _).symm
      _ = (ZMod.castHom hd (ZMod D)) (u:ZMod L) := by rw [ZMod.natCast_zmod_val]
      _ = _ := rfl
  have hi : ZMod.castHom hd (ZMod D) (parameter u) = -(↑(v⁻¹):ZMod D) := by
    rw [parameter,map_neg]
    change -(↑(ZMod.unitsMap hd (u⁻¹)):ZMod D)=_
    rw [map_inv]
  change ZMod.stdAddChar (-(j:ZMod D)*((u:ZMod L).val:ZMod D)⁻¹) = _
  rw [hv,ZMod.inv_coe_unit,hi]
  congr 1
  ring

def denominators (N : ℕ) := (range N).image (fun d => d+1)

theorem original {N : ℕ} (hd : ∀ d∈range N,4*(d+1)∣L) (u : (ZMod L)ˣ) (j : ℕ) :
    horizontal (u:ZMod L).val N (j:ℤ)=wave (denominators N) j (parameter u) := by
  rw [horizontal,wave,denominators,sum_image (by intro a _ b _ h;dsimp at h;omega)]
  exact sum_congr rfl (fun d h => row_eq d j (hd d h) u)

#print axioms row_eq
#print axioms original
end
end Arxiv.«2501.03234».ThetaHorizontalUnitWave
