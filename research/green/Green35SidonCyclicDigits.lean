import Mathlib

/-! Three mixed-radix digits for the cyclic projection of Cilleruelo–Ruzsa–Vinuesa.
The low and high digits describe a point of the additive plane. -/
namespace Green35SidonCyclic
open Finset

private def residueDigits (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val,x.val_lt⟩
  invFun x := (x.val:ZMod n)
  left_inv := ZMod.natCast_zmod_val
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

/-- Encode the low digit, middle digit and high digit at weights `1,p,ps`. -/
def digits (p s : ℕ) [NeZero p] [NeZero s] :
    (ZMod p×ZMod p)×Fin s ≃ ZMod (p*s*p) :=
  let perm : (ZMod p×ZMod p)×Fin s ≃ (Fin p×Fin s)×Fin p :=
    { toFun := fun w => ((residueDigits p w.1.2,w.2),residueDigits p w.1.1)
      invFun := fun w => (((residueDigits p).symm w.2,(residueDigits p).symm w.1.1),w.1.2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  perm.trans ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (residueDigits (p*s*p)).symm))

theorem digits_apply {p s : ℕ} [NeZero p] [NeZero s] (a b : ZMod p) (j : Fin s) :
    digits p s ((a,b),j)=((a.val+p*(j.val+s*b.val):ℕ):ZMod (p*s*p)) := rfl

/-- Borrow at one digit when an incoming borrow is present. -/
def borrow (t i h : ℕ) : ℕ := if t < i+h then 1 else 0

theorem borrow_le_one (t i h : ℕ) : borrow t i h≤1 := by unfold borrow;split <;> omega

def remaining (n t i h : ℕ) : ℕ := t+n*borrow t i h-(i+h)

theorem remaining_spec {n t i h : ℕ} (ht : t<n) (hi : i<n) (hh : h≤1) :
    remaining n t i h<n ∧ i+h+remaining n t i h=t+n*borrow t i h := by
  unfold remaining borrow
  split <;> simp only [mul_zero,mul_one,add_zero] <;> omega

theorem remaining_residue {n : ℕ} [NeZero n] (t i : ZMod n) {h : ℕ} (hh : h≤1) :
    ((remaining n t.val i.val h:ℕ):ZMod n)=t-i-(h:ZMod n) := by
  have eq := congrArg (fun x : ℕ => (x:ZMod n)) (remaining_spec t.val_lt i.val_lt hh).2
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero] at eq
  linear_combination eq

/-- The plane coordinate of a cyclic difference. The second borrow depends on
the low coordinate only when the middle digits coincide. -/
theorem digits_sub {p s : ℕ} [NeZero p] [NeZero s] (a b x y : ZMod p) (c j : Fin s) :
    let h := borrow a.val x.val 0
    let k := borrow c.val j.val h
    let r : Fin s := ⟨remaining s c.val j.val h,
      (remaining_spec c.isLt j.isLt (borrow_le_one ..)).1⟩
    digits p s ((a,b),c)-digits p s ((x,y),j) =
      digits p s ((a-x,b-y-(k:ZMod p)),r) := by
  dsimp only
  let h := borrow a.val x.val 0
  let k := borrow c.val j.val h
  let u := remaining p a.val x.val 0
  let v := remaining s c.val j.val h
  let w := remaining p b.val y.val k
  have lo := remaining_spec a.val_lt x.val_lt (by decide : 0≤1)
  have mid := remaining_spec c.isLt j.isLt (borrow_le_one a.val x.val 0)
  have hi := remaining_spec b.val_lt y.val_lt (borrow_le_one c.val j.val h)
  change u<p ∧ x.val+0+u=a.val+p*h at lo
  change v<s ∧ j.val+h+v=c.val+s*k at mid
  change w<p ∧ y.val+k+w=b.val+p*borrow b.val y.val k at hi
  have low : (a-x).val=u := by
    have e : (u:ZMod p)=a-x := by simpa [u] using remaining_residue a x (by decide : 0≤1)
    rw [←e,ZMod.val_natCast_of_lt lo.1]
  have high : (b-y-(k:ZMod p)).val=w := by
    rw [←remaining_residue b y (borrow_le_one c.val j.val h),ZMod.val_natCast_of_lt hi.1]
  have sum : u+p*(v+s*w)+(x.val+p*(j.val+s*y.val)) =
      a.val+p*(c.val+s*b.val)+(p*s*p)*borrow b.val y.val k := by
    nlinarith only [lo.2,congrArg (p*·) mid.2,congrArg (p*s*·) hi.2]
  apply sub_eq_iff_eq_add.mpr
  rw [digits_apply,digits_apply,digits_apply,low,high,←Nat.cast_add]
  change _ = ((u+p*(v+s*w)+(x.val+p*(j.val+s*y.val)):ℕ):ZMod (p*s*p))
  rw [sum,Nat.cast_add (a.val+p*(c.val+s*b.val)) _,Nat.cast_mul (p*s*p) _,
    ZMod.natCast_self,zero_mul,add_zero]

#print axioms digits_sub
#print axioms digits_apply
#print axioms remaining_spec
#print axioms remaining_residue
end Green35SidonCyclic
