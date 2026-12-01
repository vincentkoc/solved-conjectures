import Green51AmortizedFibreCover
import Green51BinaryHalfScaleBudgets

/-! # Checking the common-width budget against the sum over the bins -/

open scoped Pointwise

namespace Green51SharedLines

def roundBudget (n R : ℕ) := 1024*n*(R+1)^3

theorem total_cost_room {m b L d R n : ℕ} (mb : b+6 ≤ m) (nrows : L+1 ≤ n)
    (large : roundBudget n R ≤ 2^b) (tiny : roundBudget n R*d*2^b ≤ 2^m) :
    R*totalCharge m b L d R n ≤ 2^m := by
  let s : ℕ := 2^b
  let w : ℕ := 2^(b+6)
  let u : ℕ := 2^(m-(b+6))
  let C := roundBudget n R
  have width : w=64*s := by dsimp [w,s];rw [pow_add];ring
  have split : w*u=2^m := by dsimp [w,u];rw [←pow_add];congr 1;omega
  have cover : n ≤ C := (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (R+1)^3))
  have ls : L+1 ≤ s := nrows.trans (cover.trans large)
  have heads : 4*R ≤ 1024*(R+1)^3 := by nlinarith only [Nat.zero_le (R^3),Nat.zero_le (R^2),Nat.zero_le R]
  have a : 4*(R*n)*u ≤ 2^m := by
    apply le_trans _ split.le
    apply Nat.mul_le_mul_right
    calc 4*(R*n) = (4*R)*n := by ring
         _ ≤ (1024*(R+1)^3)*n := Nat.mul_le_mul_right _ heads
         _ = C := by dsimp [C,roundBudget];ring
         _ ≤ s := large
         _ ≤ w := by rw [width];exact Nat.le_mul_of_pos_left _ (by decide)
  have bins : R^2*w+256*(L+1) ≤ (64*R^2+256)*s := by
    rw [width];nlinarith only [Nat.mul_le_mul_left 256 ls]
  have coeff : 2*R*(64*R^2+256) ≤ 1024*(R+1)^3 := by
    nlinarith only [Nat.zero_le (R^3),Nat.zero_le (R^2),Nat.zero_le R]
  have bnd : (2*(R*n)*(R^2*w+256*(L+1)))*d ≤ 2^m := by
    calc _ ≤ (2*(R*n)*((64*R^2+256)*s))*d :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bins)
         _ = (2*R*(64*R^2+256))*(n*s*d) := by ring
         _ ≤ (1024*(R+1)^3)*(n*s*d) := Nat.mul_le_mul_right _ coeff
         _ = roundBudget n R*d*2^b := by dsimp [s,roundBudget];ring
         _ ≤ _ := tiny
  change R*(n*(2*u+d*R^2*w+(L+1)*(256*d))) ≤ 2^m
  nlinarith only [a,bnd]

theorem summed_room {m b d R n : ℕ} (mp : 20 ≤ m) (bp : b ≤ m/2-6) (np : m+1 ≤ n)
    (large : roundBudget n R ≤ 2^b) (tiny : roundBudget n R*d*2^b ≤ 2^m) :
    let L := m/2-6-b
    let l := 2^(m-2)
    d+l+R ≤ 2^m ∧ d*d ≤ l*((2^(b+L))*(2^(b+L))+1) ∧ 2*(b+L+6) ≤ m ∧
      16*d*2^(b+6) ≤ 2^m ∧ R*totalCharge m b L d R n ≤ 2^m ∧ 8*d*(R+1) ≤ 2^m := by
  have base : overhead m 1 R ≤ roundBudget n R := by
    simp only [overhead,roundBudget,mul_one]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ np)
  obtain ⟨space,Pairs,axes,thin,_,ext⟩ := half_scale_room (m := m) (n := 1) (d := d) mp bp
    (by decide) (base.trans large)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ base)).trans tiny)
  have eq : b+(m/2-6-b)=m/2-6 := by omega
  refine ⟨space,by simpa only [eq] using Pairs,by omega,thin,?_,ext⟩
  apply total_cost_room (by omega) (by omega) large tiny

end Green51SharedLines

#print axioms Green51SharedLines.total_cost_room
#print axioms Green51SharedLines.summed_room
