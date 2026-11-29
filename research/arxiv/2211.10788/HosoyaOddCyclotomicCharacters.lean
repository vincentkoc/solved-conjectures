import HosoyaQuadraticPeriods
import HosoyaOddDivisorRootLaw
/-! Galois conjugation of the two quadratic periods attached to the odd affine action. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial QuinticTests DicksonModels DicksonDivisors PrimaryObstructions Erdos478.FrobeniusCounts HosoyaRadicalClasses
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def unitAt {d n : ℕ} (h : d∣n) (u : (ZMod n)ˣ) : (ZMod d)ˣ :=
  Units.map (ZMod.castHom h (ZMod d)).toMonoidHom u

theorem unitAt_neg {d n : ℕ} (h : d∣n) (u : (ZMod n)ˣ) : unitAt h (-u)= -unitAt h u := by
  ext
  exact map_neg (ZMod.castHom h (ZMod d)) _

namespace Layer
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

/-- The cyclotomic unit reduces to the same exponent at a divisor level. -/
theorem lower_exponent {d : ℕ} [NeZero d] (h : d∣n) {g : Aut K} {u : (ZMod n)ˣ}
    (ex : L.phase u.val=g L.z) :
    let low := L.atDivisor (Nat.div_mul_cancel h)
    g low.z=low.z^(unitAt h u).val.val := by
  let low := L.atDivisor (Nat.div_mul_cancel h)
  change g (L.z^(n/d))=low.z^(unitAt h u).val.val
  have cast : (unitAt h u).val=(u.val.val:ZMod d) :=
    (congrArg (ZMod.castHom h (ZMod d)) (ZMod.natCast_zmod_val u.val).symm).trans (map_natCast _ _)
  rw [map_pow,←ex,cast,ZMod.val_natCast,←pow_eq_pow_mod _ low.primitive.pow_eq_one]
  change (L.z^u.val.val)^(n/d)=(L.z^(n/d))^u.val.val
  rw [←pow_mul,←pow_mul,Nat.mul_comm]

theorem slope_fixed {g : Aut K} {m : (ZMod n)ˣ} (hm : L.phase m.val=g L.z)
    (fixed : g L.disc=L.disc) : (L.action g).slope=m := by
  have fw (b : Bool) : (g (L.lift b))^n=(L.lift b)^n := by
    rw [←map_pow,L.power,L.map_ratio]
    cases b <;> simp [torusValue,fixed,_root_.map_ofNat]
  choose d hd using fun b => L.translate (L.lift_ne b) (fw b)
  exact congrArg Motion.slope (L.forward_motion hm hd)

theorem slope_reversed {g : Aut K} {m : (ZMod n)ˣ} (hm : L.phase m.val=g L.z)
    (flip : g L.disc= -L.disc) : (L.action g).slope= -m := by
  have rev (b : Bool) : ((g (L.lift b))⁻¹)^n=(L.lift b)^n := by
    rw [inv_pow,←map_pow,L.power,L.map_ratio]
    apply inv_eq_of_mul_eq_one_left
    have eq := (torus_pair L.disc_sq b).2
    cases b <;> simpa [torusValue,flip,_root_.map_ofNat,mul_comm] using eq
  choose d hd using fun b => L.translate (L.lift_ne b) (rev b)
  have eq : L.action g=⟨-m,d false,d true⟩ := by
    apply L.realize_unique (L.action_spec g)
    intro b i
    cases b <;> simpa only [Motion.apply,Bool.false_eq_true,if_false,if_true,Units.val_neg,neg_mul,sub_eq_add_neg] using L.reverse_node hm (hd _) i
  exact congrArg Motion.slope eq

private theorem transport_sign {g : Aut K} {r s c : K} (sq : r^2=s^2)
    (eq : g r=c*r) : g s=c*s := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · simpa only [←h] using eq
  · rw [show s= -r by rw [h,neg_neg],map_neg,eq,mul_neg]

def cycloChar {p : ℕ} [Fact p.Prime] (h : p∣n) (u : (ZMod n)ˣ) : ℤ :=
  quadraticChar (ZMod p) (unitAt h u)

theorem disc_character (h5 : 5∣n) {g : Aut K} {u : (ZMod n)ˣ} (ex : L.phase u.val=g L.z) :
    g L.disc=(cycloChar h5 u:K)*L.disc := by
  let low := L.atDivisor (Nat.div_mul_cancel h5)
  exact transport_sign ((QuadraticPeriod.five_sq low.primitive).trans L.disc_sq.symm)
    (QuadraticPeriod.map_period low.primitive g.toRingHom _ (L.lower_exponent h5 ex))

theorem eleven_character (h5 : 5∣n) (h11 : 11∣n) (g : Aut K) :
    let w := QuadraticPeriod.period 11 (L.atDivisor (Nat.div_mul_cancel h11)).z
    g w=((cycloChar h5 (L.action g).slope*cycloChar h11 (L.action g).slope:ℤ):K)*w := by
  obtain ⟨u,ex⟩ := L.exponent g
  let low := L.atDivisor (Nat.div_mul_cancel h11)
  have move := QuadraticPeriod.map_period low.primitive g.toRingHom (unitAt h11 u) (L.lower_exponent h11 ex)
  change g (QuadraticPeriod.period 11 low.z)=(cycloChar h11 u:K)*QuadraticPeriod.period 11 low.z at move
  have act := L.disc_character h5 ex
  have posneg := quadraticChar_dichotomy (unitAt h5 u).ne_zero
  change cycloChar h5 u=1 ∨ cycloChar h5 u= -1 at posneg
  rcases posneg with plus|minus
  · have eq := L.slope_fixed ex (by simpa [plus] using act)
    simpa only [eq,plus,one_mul] using move
  · have eq := L.slope_reversed ex (by simpa [minus] using act)
    have neg5 : cycloChar h5 (-u)=cycloChar h5 u := by
      unfold cycloChar
      rw [unitAt_neg,Units.val_neg,←neg_one_mul (unitAt h5 u).val,map_mul,QuadraticPeriod.char5_neg_one,one_mul]
    have neg11 : cycloChar h11 (-u)= -cycloChar h11 u := by
      unfold cycloChar
      rw [unitAt_neg,Units.val_neg,←neg_one_mul (unitAt h11 u).val,map_mul,QuadraticPeriod.char11_neg_one,neg_one_mul]
    simpa only [eq,neg5,neg11,minus,neg_mul_neg,one_mul] using move

#print axioms disc_character
#print axioms eleven_character
end Layer
end
end Arxiv.«2211.10788».OddHosoyaAction
