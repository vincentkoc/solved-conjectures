import Green51BinaryWidthSplit

/-! # Size and collision budgets for a binary fibre and its color classes -/

open scoped Pointwise

namespace Green51SharedLines

theorem complementary_room {q u w h : ℕ} (split : u*w=q) (width : w=64*h) (square : w*w ≤ q) :
    32*h*w ≤ q ∧ 16*h*(u+w) ≤ q := by
  have id := congrArg (fun z : ℕ => z*u) width
  have id' := congrArg (fun z : ℕ => z*w) width
  constructor <;> nlinarith only [split,square,id,id',Nat.zero_le (h*w),Nat.zero_le (h*u)]

theorem grouped_budget {q u w h d y : ℕ} (qp : 0 < q) (wp : 0 < w) (split : u*w=q)
    (width : w=64*h) (square : w*w ≤ q) (budget : y*h ≤ 2*d) :
    let g := 1+128*d*w/q
    16*(h+(y*h+d)/g)*w ≤ q ∧ g*u+y*w ≤ u+256*d := by
  let g := 1+128*d*w/q
  let t := (y*h+d)/g
  let r := 128*d*w/q
  have gp : 0 < g := by dsimp [g];positivity
  have above : 128*d*w < g*q := by
    apply (Nat.div_lt_iff_lt_mul qp).mp
    simpa only [g,Nat.add_comm 1] using Nat.lt_succ_self (128*d*w/q)
  have hold : t*g ≤ 3*d := (Nat.div_mul_le_self _ _).trans (by omega)
  have localRoom : 32*t*w ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ gp
    calc
      (32*t*w)*g = 32*(t*g)*w := by ring
      _ ≤ 32*(3*d)*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hold)
      _ ≤ 128*d*w := by nlinarith only [Nat.zero_le (d*w)]
      _ ≤ q*g := above.le.trans_eq (Nat.mul_comm _ _)
  have rootRoom := (complementary_room split width square).1
  have extent : r*u ≤ 128*d := by
    have rle : r*q ≤ 128*d*w := Nat.div_mul_le_self _ _
    rw [←split,←Nat.mul_assoc] at rle
    exact Nat.le_of_mul_le_mul_right rle wp
  have tail := Nat.mul_le_mul_left 64 budget
  change 16*(h+t)*w ≤ q ∧ (1+r)*u+y*w ≤ u+256*d
  constructor
  · nlinarith only [localRoom,rootRoom]
  · rw [Nat.add_mul,one_mul,width]
    nlinarith only [tail,extent]

theorem phase_room {q u w d h v : ℕ} (off : 16*d*w ≤ q) (on : 16*h*(u+w) ≤ q) (units : q ≤ 2*v) :
    (2*d*(v*w)+h*(u+w)*q)*4 ≤ v*q := by
  have a := Nat.mul_le_mul_right v off
  have b := (Nat.mul_le_mul_right q on).trans (Nat.mul_le_mul_right q units)
  nlinarith only [a,b]

end Green51SharedLines

#print axioms Green51SharedLines.complementary_room
#print axioms Green51SharedLines.grouped_budget
#print axioms Green51SharedLines.phase_room
