import HosoyaOddJointRootLaw

/-! Reduction of the common affine root action at every divisor of an odd level. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial QuinticTests PrimaryObstructions DicksonModels DicksonDivisors Erdos478.FrobeniusCounts
noncomputable section

def Motion.reduce {n d : ℕ} (h : d∣n) (M : Motion n) : Motion d :=
  let f := ZMod.castHom h (ZMod d)
  ⟨Units.map f.toMonoidHom M.slope,f M.source,f M.target⟩

theorem Motion.reduce_apply {n d : ℕ} (h : d∣n) (M : Motion n) (b : Bool) (i : ZMod n) :
    (M.reduce h).apply b (ZMod.castHom h (ZMod d) i)=ZMod.castHom h (ZMod d) (M.apply b i) := by
  cases b <;> unfold Motion.apply <;> rw [map_add,map_mul] <;> rfl

namespace Layer
variable {K : Type*} [Field K] [Algebra ℚ K] {n d : ℕ} [NeZero n] [NeZero d] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def atDivisor {r : ℕ} (eq : r*d=n) : Layer K d where
  incl := L.incl
  z := L.z^r
  primitive := L.primitive.pow (NeZero.pos n) eq.symm
  lift b := L.lift b^r
  power b := by rw [←pow_mul,eq,L.power]

omit [NeZero d] in
private theorem phase_reduce {r : ℕ} (eq : r*d=n) (h : d∣n) (i : ZMod n) :
    (L.atDivisor eq).phase (ZMod.castHom h (ZMod d) i)=L.phase i^r := by
  let low := L.atDivisor eq
  have z : ZMod.castHom h (ZMod d) i=(i.val : ZMod d) := by
    exact (congrArg (ZMod.castHom h (ZMod d)) (ZMod.natCast_zmod_val i).symm).trans (map_natCast _ _)
  have per : low.z^(i.val%d)=low.z^i.val := by
    simpa only [←low.primitive.eq_orderOf] using pow_mod_orderOf low.z i.val
  rw [z,phase,ZMod.val_natCast,per]
  change (L.z^r)^i.val=(L.z^i.val)^r
  rw [←pow_mul,←pow_mul,Nat.mul_comm]

omit [NeZero d] in
private theorem node_reduce {r : ℕ} (eq : r*d=n) (h : d∣n) (b : Bool) (i : ZMod n) :
    (L.atDivisor eq).node b (ZMod.castHom h (ZMod d) i)=
      Data.scale b*D r (L.node b i/Data.scale b) := by
  have nz : (Data.scale b : K)≠0 := by cases b <;> norm_num [Data.scale]
  rw [node,L.phase_reduce eq h,show (L.atDivisor eq).lift b=L.lift b^r from rfl,←mul_pow,
    ←eval_trace (mul_ne_zero (L.lift_ne b) (L.phase_ne i))]
  simp [node,nz,mul_div_cancel_left₀]

theorem action_reduce {r : ℕ} (eq : r*d=n) (h : d∣n) (g : Aut K) :
    (L.atDivisor eq).action g=(L.action g).reduce h := by
  apply (L.atDivisor eq).realize_unique ((L.atDivisor eq).action_spec g)
  intro b j
  obtain ⟨i,rfl⟩ := ZMod.castHom_surjective h j
  have sc : g (Data.scale b : K)=Data.scale b := by cases b <;> simp [Data.scale,_root_.map_ofNat]
  rw [Motion.reduce_apply,L.node_reduce eq h,L.node_reduce eq h,map_mul,sc]
  congr 1
  change g.toRingHom (D r _)=_
  rw [map_D]
  congr 1
  change g (_ / _) = _ / _
  rw [map_div₀,sc,L.action_spec]

#print axioms action_reduce
end Layer
end
end Arxiv.«2211.10788».OddHosoyaAction
