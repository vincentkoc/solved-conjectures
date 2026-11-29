import Erdos722CommonEvaluationFibres
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The centralizer of every subgroup defined by binary slope rows -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
  SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
variable {d : ℕ}

private theorem all_constants (W : RowSpace d) (a : Fibre) : shift (d:=d) (fun _ => a)∈rowFields W := by
  refine ⟨fun _ => a,by simp [Annihilates,constants_zero],?_⟩
  exact congrArg shift (funext fun x => (interpolate_const a x).symm)

theorem centralizer_iff (W : RowSpace d) (e : Perm (Point d)) :
    e∈Subgroup.centralizer (rowFields W) ↔ ∃ (b : Perm (Cube d)) (t : Cube d → Fibre),
      (∀ x,x+b x∈common W) ∧ e=pointForm b 1 t := by
  constructor
  · intro h
    have eq (p : Perm (Point d)) (hp : p∈rowFields W) (z : Point d) :
        p (e z)=e (p z) := Equiv.congr_fun ((Subgroup.mem_centralizer_iff.mp h) p hp) z
    have acts (x : Cube d) (a : Fibre) :
        e (x,a)=((e (x,0)).1,(e (x,0)).2+a) := by
      have k := eq _ (all_constants W a) (x,0)
      simpa only [shift_apply,zero_add] using k.symm
    have part (x y : Cube d) (a c : Fibre) : x=y ↔ (e (x,a)).1=(e (y,c)).1 := by
      rw [acts x a,acts y c]
      change x=y ↔ (e (x,0)).1=(e (y,0)).1
      refine ⟨fun k => k ▸ rfl,fun k => ?_⟩
      let v := (e (x,0)).2+(e (y,0)).2
      have m : e (x,v)=e (y,0) := by
        rw [acts x v]
        apply Prod.ext
        · exact k
        · change (e (x,0)).2+((e (x,0)).2+(e (y,0)).2)=(e (y,0)).2
          rw [←add_assoc,fibre_double,zero_add]
      exact congrArg Prod.fst (e.injective m)
    obtain ⟨b,v,ev⟩ := fibre_coordinates (0 : Fibre) e part
    let t (x : Cube d) := (e (x,0)).2
    have form (x : Cube d) (a : Fibre) : e (x,a)=(b x,a+t x) := by
      rw [acts x a]
      have base : (e (x,0)).1=b x := congrArg Prod.fst (ev x 0)
      exact Prod.ext base (add_comm _ _)
    refine ⟨b,t,fun x => (agrees_iff_common W x (b x)).mp ?_,?_⟩
    · intro v hv
      have k := eq _ (show shift (interpolate v)∈rowFields W from ⟨v,hv,rfl⟩) (x,0)
      simp only [shift_apply,zero_add,form] at k
      have s := congrArg Prod.snd k
      change t x+interpolate v (b x)=interpolate v x+t x at s
      rw [add_comm] at s
      exact (add_right_cancel s).symm
    · apply Equiv.ext
      rintro ⟨x,a⟩
      rw [form]
      change (b x,a+t x)=(b x,move 1 a+t x)
      rw [move_one]
  · rintro ⟨b,t,bh,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    apply Equiv.ext
    rintro ⟨x,a⟩
    simp only [Perm.mul_apply,shift_apply]
    change (b x,(move 1 a+t x)+interpolate v (b x))=(b x,move 1 (a+interpolate v x)+t x)
    rw [←(agrees_iff_common W x (b x)).mpr (bh x) v hv,move_one,move_one]
    congr 1
    ac_rfl

theorem transport_centralizer {A B : Type*} [Group A] [Group B] (m : A ≃* B)
    {S : Set A} {T : Set B} (h : ∀ a,m a∈T ↔ a∈S) (a : A) :
    m a∈Subgroup.centralizer T ↔ a∈Subgroup.centralizer S := by
  simp only [Subgroup.mem_centralizer_iff]
  constructor
  · intro k x hx
    apply m.injective
    rw [map_mul,map_mul]
    exact k _ ((h x).mpr hx)
  · intro k y hy
    obtain ⟨x,rfl⟩ := m.surjective y
    rw [←map_mul,←map_mul,k x ((h x).mp hy)]

#print axioms centralizer_iff
#print axioms transport_centralizer
end
end Erdos722.MotionNormalizer
