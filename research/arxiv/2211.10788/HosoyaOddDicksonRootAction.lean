import HosoyaOddAffineMotions
import HosoyaOddDicksonRootCoordinates

/-! The two affine root actions have the same multiplier. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Layer
open Polynomial QuinticTests DicksonModels DicksonDivisors PrimaryObstructions Erdos478.FrobeniusCounts HosoyaRadicalClasses
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

private theorem map_trace (g : Aut K) (x : K) : g (traceValue x)=traceValue (g x) := by
  simp [traceValue]

theorem translate {a v : K} (ha : a≠0) (hv : v^n=a^n) :
    ∃ d : ZMod n, v=a*L.phase d := by
  obtain ⟨d,hd⟩ := L.phase_exists (x:=v/a) (by rw [div_pow,hv,div_self (pow_ne_zero _ ha)])
  exact ⟨d,by rw [hd]; field_simp⟩

omit [NeZero n] in
private theorem map_node (g : Aut K) (b : Bool) (i : ZMod n) :
    g (L.node b i)=Data.scale b * traceValue (g (L.lift b)*g (L.phase i)) := by
  simp only [node,map_mul,map_trace]
  cases b <;> simp [Data.scale,_root_.map_ofNat]

theorem forward_node {b : Bool} {g : Aut K} {m d : ZMod n}
    (hm : L.phase m=g L.z) (hd : g (L.lift b)=L.lift b*L.phase d) (i : ZMod n) :
    g (L.node b i)=L.node b (d+m*i) := by
  rw [L.map_node,hd]
  have move : g (L.phase i)=L.phase (m*i) := by rw [L.phase_mul,hm,phase,map_pow]
  rw [move,node,L.phase_add,mul_assoc]

theorem reverse_node {b : Bool} {g : Aut K} {m d : ZMod n}
    (hm : L.phase m=g L.z) (hd : (g (L.lift b))⁻¹=L.lift b*L.phase d) (i : ZMod n) :
    g (L.node b i)=L.node b (d-m*i) := by
  rw [L.map_node]
  have move : g (L.phase i)=L.phase (m*i) := by rw [L.phase_mul,hm,phase,map_pow]
  have flip (v : K) : traceValue v=traceValue v⁻¹ := by simp [traceValue,add_comm]
  rw [flip (g (L.lift b)*g (L.phase i)),mul_inv_rev,move,hd,node,sub_eq_add_neg,
    L.phase_add,L.phase_neg]
  congr 2
  ring


theorem exponent (g : Aut K) : ∃ m : (ZMod n)ˣ, L.phase m.val=g L.z := by
  obtain ⟨i,eq⟩ := L.phase_exists (x:=g L.z) (by rw [←map_pow,L.primitive.pow_eq_one,map_one])
  have prim : IsPrimitiveRoot (L.phase i) n := by rw [eq]; exact L.primitive.map_of_injective (f:=g.toRingHom) g.injective
  have cop := (L.primitive.pow_iff_coprime (NeZero.pos n) i.val).mp prim
  refine ⟨ZMod.unitOfCoprime i.val cop,?_⟩
  simpa only [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val] using eq

def realizes (g : Aut K) (M : Motion n) := ∀ b i, g (L.node b i)=L.node b (M.apply b i)

theorem realize {g : Aut K} {m : (ZMod n)ˣ} (hm : L.phase m.val=g L.z) :
    ∃ M : Motion n, L.realizes g M ∧ (M.slope=m ∨ M.slope= -m) := by
  rcases L.orientation g with fw|rv
  · choose d hd using fun b => L.translate (L.lift_ne b) (fw b)
    refine ⟨⟨m,d false,d true⟩,?_,Or.inl rfl⟩
    intro b i
    cases b <;> exact L.forward_node hm (hd _) _
  · have rev (b : Bool) : ((g (L.lift b))⁻¹)^n=(L.lift b)^n := by rw [inv_pow,rv,inv_inv]
    choose d hd using fun b => L.translate (L.lift_ne b) (rev b)
    refine ⟨⟨-m,d false,d true⟩,?_,Or.inr rfl⟩
    intro b i
    cases b <;> simpa only [Motion.apply,Bool.false_eq_true,if_false,if_true,Units.val_neg,neg_mul,sub_eq_add_neg] using L.reverse_node hm (hd _) i

theorem realize_unique {g : Aut K} {a b : Motion n} (ha : L.realizes g a)
    (hb : L.realizes g b) : a=b :=
  Motion.eq_of_apply fun x i => L.node_injective x ((ha x i).symm.trans (hb x i))

private def move (g : Aut K) : Motion n :=
  (L.realize (L.exponent g).choose_spec).choose

private theorem move_spec (g : Aut K) : L.realizes g (L.move g) :=
  (L.realize (L.exponent g).choose_spec).choose_spec.1

/-- The Galois action on both Dickson root sets has one common multiplier. -/
def action : Aut K →* Motion n where
  toFun := L.move
  map_one' := L.realize_unique (L.move_spec 1) (by intro b i; simp)
  map_mul' g h := L.realize_unique (L.move_spec (g*h)) (by
    intro b i
    rw [AlgEquiv.mul_apply,L.move_spec h,L.move_spec g,Motion.mul_apply])

theorem action_spec (g : Aut K) : L.realizes g (L.action g) := L.move_spec g

theorem slope_alternative {m : (ZMod n)ˣ} {g : Aut K} (hm : L.phase m.val=g L.z) :
    (L.action g).slope=m ∨ (L.action g).slope= -m := by
  obtain ⟨M,real,sgn⟩ := L.realize hm
  rw [L.realize_unique (L.action_spec g) real]
  exact sgn

#print axioms action_spec

end
end Arxiv.«2211.10788».OddHosoyaAction.Layer
