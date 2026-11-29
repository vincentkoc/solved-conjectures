import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-! Quadratic periods in the phase field of an odd Hosoya level. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.QuadraticPeriod
open Finset AddChar MulChar
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

/-- The cyclotomic Gauss sum for the unique quadratic character modulo p. -/
def period (p : ℕ) [Fact p.Prime] (z : K) : K :=
  ∑ i : ZMod p,(quadraticChar (ZMod p) i:K)*z^i.val

private def lifted (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K)

omit [CharZero K] in
private theorem sum_eq {z : K} (hz : z^p=1) :
    period p z=gaussSum (lifted p K) (zmodChar p hz) := rfl

theorem period_sq {z : K} (hz : IsPrimitiveRoot z p) (hp : p≠2) :
    period p z^2=(quadraticChar (ZMod p) (-1):K)*(p:K) := by
  have nx : lifted p K≠1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=K))).mpr
      (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p)≠2))
  have quadratic : (lifted p K).IsQuadratic := (quadraticChar_isQuadratic (F:=ZMod p)).comp _
  rw [sum_eq hz.pow_eq_one]
  simpa [lifted,ZMod.card] using gaussSum_sq nx quadratic (zmodChar_primitive_of_primitive_root p hz)

theorem map_period {z : K} (hz : IsPrimitiveRoot z p) (g : K →+* K) (u : (ZMod p)ˣ)
    (image : g z=z^u.val.val) :
    g (period p z)=(quadraticChar (ZMod p) u:K)*period p z := by
  let ψ := zmodChar p hz.pow_eq_one
  have move : g (period p z)=gaussSum (lifted p K) (ψ.mulShift u) := by
    simp only [period,map_sum,map_mul,map_intCast,map_pow,image,gaussSum,AddChar.mulShift_apply,
      ψ,zmodChar_apply,lifted,ringHomComp_apply,Int.coe_castRingHom]
    refine sum_congr rfl fun i _ => ?_
    rw [←pow_mul,ZMod.val_mul,pow_eq_pow_mod _ hz.pow_eq_one]
  rw [move,gaussSum_mulShift_eq,(show (lifted p K).IsQuadratic from
    (quadraticChar_isQuadratic (F:=ZMod p)).comp _).inv,←sum_eq]
  rfl

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem char5_neg_one : quadraticChar (ZMod 5) (-1)=1 := by
  rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide),ZMod.card]
  decide

theorem char11_neg_one : quadraticChar (ZMod 11) (-1)= -1 := by
  rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide),ZMod.card]
  decide

theorem five_sq {z : K} (hz : IsPrimitiveRoot z 5) : period 5 z^2=5 := by
  simpa only [char5_neg_one,Int.cast_one,one_mul,Nat.cast_ofNat] using period_sq hz (by decide)

theorem eleven_sq {z : K} (hz : IsPrimitiveRoot z 11) : period 11 z^2= -11 := by
  simpa only [char11_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul,Nat.cast_ofNat] using
    period_sq hz (by decide)

#print axioms five_sq
#print axioms eleven_sq

#print axioms period_sq
#print axioms map_period
end
end Arxiv.«2211.10788».OddHosoyaAction.QuadraticPeriod
