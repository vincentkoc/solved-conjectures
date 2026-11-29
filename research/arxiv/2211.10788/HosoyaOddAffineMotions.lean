import Mathlib.Tactic

/-! Affine motions of two cyclic sets with a common linear part. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
structure Motion (n : ℕ) where
  slope : (ZMod n)ˣ
  source : ZMod n
  target : ZMod n
  deriving DecidableEq

namespace Motion
variable {n : ℕ}

@[ext] theorem ext {x y : Motion n} (s : x.slope=y.slope)
    (u : x.source=y.source) (v : x.target=y.target) : x=y := by cases x; cases y; simp_all

def coordinates : Motion n ≃ (ZMod n)ˣ × ZMod n × ZMod n where
  toFun g := (g.slope,g.source,g.target)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero n] : Fintype (Motion n) := Fintype.ofEquiv _ coordinates.symm

instance : One (Motion n) := ⟨⟨1,0,0⟩⟩
instance : Mul (Motion n) := ⟨fun g h => ⟨g.slope*h.slope,g.source+g.slope.val*h.source,g.target+g.slope.val*h.target⟩⟩
instance : Inv (Motion n) := ⟨fun g => ⟨g.slope⁻¹,-(g.slope⁻¹.val*g.source),-(g.slope⁻¹.val*g.target)⟩⟩

@[simp] theorem one_slope : (1:Motion n).slope=1 := rfl
@[simp] theorem one_source : (1:Motion n).source=0 := rfl
@[simp] theorem one_target : (1:Motion n).target=0 := rfl
@[simp] theorem mul_slope (g h : Motion n) : (g*h).slope=g.slope*h.slope := rfl
@[simp] theorem mul_source (g h : Motion n) : (g*h).source=g.source+g.slope.val*h.source := rfl
@[simp] theorem mul_target (g h : Motion n) : (g*h).target=g.target+g.slope.val*h.target := rfl
@[simp] theorem inv_slope (g : Motion n) : g⁻¹.slope=g.slope⁻¹ := rfl
@[simp] theorem inv_source (g : Motion n) : g⁻¹.source= -(g.slope⁻¹.val*g.source) := rfl
@[simp] theorem inv_target (g : Motion n) : g⁻¹.target= -(g.slope⁻¹.val*g.target) := rfl

instance : Group (Motion n) where
  mul_assoc a b c := by apply ext <;> simp [mul_assoc,mul_add,add_assoc]
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  inv_mul_cancel a := by apply ext <;> simp

def apply (g : Motion n) (b : Bool) (i : ZMod n) : ZMod n :=
  (if b then g.target else g.source)+g.slope.val*i

@[simp] theorem one_apply (b : Bool) (i : ZMod n) : apply (1:Motion n) b i=i := by cases b <;> simp [apply]
@[simp] theorem mul_apply (g h : Motion n) (b : Bool) (i : ZMod n) :
    (g*h).apply b i=g.apply b (h.apply b i) := by
  cases b <;> simp only [apply,Bool.false_eq_true,if_false,if_true] <;>
    change _+_+((_: (ZMod n)ˣ)*_).val*i = _ + _*(_+_*i) <;> simp only [Units.val_mul] <;> ring

theorem eq_of_apply {g h : Motion n} (eq : ∀ b i, g.apply b i=h.apply b i) : g=h := by
  have u : g.source=h.source := by simpa [apply] using eq false 0
  have v : g.target=h.target := by simpa [apply] using eq true 0
  exact ext (Units.ext (by simpa [apply,u] using eq false 1)) u v

/-- Independent translations and a surjective linear part imply a full affine image. -/
theorem onto {G : Type*} [Group G] (f : G →* Motion n)
    (translations : ∀ x y, ∃ g, f g=⟨1,x,y⟩)
    (slopes : ∀ a, ∃ g, (f g).slope=a) : Function.Surjective f := by
  rintro ⟨a,x,y⟩
  obtain ⟨g,eq⟩ := slopes a
  obtain ⟨t,shift⟩ := translations (x-(f g).source) (y-(f g).target)
  refine ⟨t*g,?_⟩
  rw [map_mul,shift]
  apply ext
  · exact (one_mul _).trans eq
  · change x-(f g).source + ((1:(ZMod n)ˣ):ZMod n)*(f g).source=x
    simp
  · change y-(f g).target + ((1:(ZMod n)ˣ):ZMod n)*(f g).target=y
    simp
#print axioms onto
end Motion
end Arxiv.«2211.10788».OddHosoyaAction
