import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Two solutions of the norm-minus-eleven equation give an integral Pell unit after one sign choice. -/
namespace CunninghamChain.JonesPellGap

private theorem align {A B u v : ℤ} (aa : A^2-3*u^2 = -11) (bb : B^2-3*v^2 = -11)
    (inv : (A:ZMod 11)≠0) :
    ∃ w : ℤ,(w=v ∨ w= -v) ∧ (11:ℤ)∣A*B-3*u*w ∧ (11:ℤ)∣A*w-B*u := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have a : (A:ZMod 11)^2-3*(u:ZMod 11)^2=0 := by
    have h := congrArg (fun n : ℤ => (n:ZMod 11)) aa
    push_cast at h
    exact h.trans (by decide)
  have b : (B:ZMod 11)^2-3*(v:ZMod 11)^2=0 := by
    have h := congrArg (fun n : ℤ => (n:ZMod 11)) bb
    push_cast at h
    exact h.trans (by decide)
  have pair : ((A:ZMod 11)*v-B*u)*(A*v+B*u)=0 := by
    linear_combination (v:ZMod 11)^2*a-(u:ZMod 11)^2*b
  have choose (w : ℤ) (eq : (A:ZMod 11)*w-B*u=0) :
      (11:ℤ)∣A*B-3*u*w ∧ (11:ℤ)∣A*w-B*u := by
    have z : (A:ZMod 11)*(A*B-3*u*w)=0 := by
      linear_combination (B:ZMod 11)*a-3*(u:ZMod 11)*eq
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      push_cast;exact (mul_eq_zero.mp z).resolve_left inv
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      push_cast;exact eq
  rcases mul_eq_zero.mp pair with h|h
  · exact ⟨v,Or.inl rfl,choose v h⟩
  · exact ⟨-v,Or.inr rfl,choose (-v) (by push_cast;linear_combination -h)⟩

theorem norm_quotient {A B u v : ℤ} (aa : A^2-3*u^2 = -11) (bb : B^2-3*v^2 = -11)
    (inv : (A:ZMod 11)≠0) :
    ∃ w X Y : ℤ,(w=v ∨ w= -v) ∧ 11*X=A*B-3*u*w ∧
      11*Y=A*w-B*u ∧ X^2-3*Y^2=1 ∧ A*X+3*u*Y= -B := by
  obtain ⟨w,sign,⟨X,hX⟩,⟨Y,hY⟩⟩ := align aa bb inv
  have wb : B^2-3*w^2 = -11 := by rcases sign with rfl|rfl <;> simpa using bb
  have prod : (A*B-3*u*w)^2-3*(A*w-B*u)^2=121 := calc
    _ = (A^2-3*u^2)*(B^2-3*w^2) := by ring
    _ = _ := by rw [aa,wb];decide
  have add : A*(A*B-3*u*w)+3*u*(A*w-B*u)= -11*B := by linear_combination B*aa
  rw [hX,hY] at prod add
  exact ⟨w,X,Y,sign,hX.symm,hY.symm,by nlinarith only [prod],by nlinarith only [add]⟩

#print axioms norm_quotient
end CunninghamChain.JonesPellGap
