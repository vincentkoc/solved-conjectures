import Green51StratifiedLineCoverage

/-! # Budgets for all slope classes up to half of the binary field dimension -/

open scoped Pointwise

namespace Green51SharedLines

def overhead (m n R : ℕ) := 1024*((m+1)*n)*(R+1)^3

theorem bin_total_cost {m b M d R n : ℕ} (mb : b+6 ≤ m) (top : M ≤ m)
    (large : overhead m n R ≤ 2^b) (tiny : overhead m n R*d*2^b ≤ 2^m) :
    R*((M+1)*binSize m b d R n) ≤ 2^m := by
  let s : ℕ := 2^b
  let w : ℕ := 2^(b+6)
  let u : ℕ := 2^(m-(b+6))
  let P := (m+1)*n
  let C := overhead m n R
  have sp : 0 < s := by dsimp [s];positivity
  have width : w=64*s := by dsimp [w,s];rw [pow_add];ring
  have split : w*u=2^m := by dsimp [w,u];rw [←pow_add];congr 1;omega
  have heads : 2*R ≤ 1024*(R+1)^3 := by nlinarith only [Nat.zero_le (R^3),Nat.zero_le (R^2),Nat.zero_le R]
  have a : 2*(R*P)*u ≤ 2^m := by
    apply le_trans _ split.le
    apply Nat.mul_le_mul_right
    calc 2*(R*P) = (2*R)*P := by ring
         _ ≤ (1024*(R+1)^3)*P := Nat.mul_le_mul_right _ heads
         _ = C := by dsimp [C,overhead,P];ring
         _ ≤ s := large
         _ ≤ w := by rw [width];exact Nat.le_mul_of_pos_left _ (by decide)
  have bins : R^2*w+256 ≤ (64*R^2+256)*s := by
    rw [width]
    nlinarith only [Nat.le_mul_of_pos_right 256 sp]
  have coeff : 2*R*(64*R^2+256) ≤ 1024*(R+1)^3 := by
    nlinarith only [Nat.zero_le (R^3),Nat.zero_le (R^2),Nat.zero_le R]
  have bnd : (2*(R*P)*(R^2*w+256))*d ≤ 2^m := by
    calc _ ≤ (2*(R*P)*((64*R^2+256)*s))*d :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bins)
         _ = (2*R*(64*R^2+256))*(P*s*d) := by ring
         _ ≤ (1024*(R+1)^3)*(P*s*d) := Nat.mul_le_mul_right _ coeff
         _ = overhead m n R*d*2^b := by dsimp [P,s,overhead];ring
         _ ≤ _ := tiny
  have result : R*P*(u+d*(R^2*w+256)) ≤ 2^m := by nlinarith only [a,bnd]
  calc _ ≤ R*((m+1)*binSize m b d R n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ top))
       _ = R*P*(u+d*(R^2*w+256)) := by dsimp [binSize,P,u,w];ring
       _ ≤ _ := result

theorem half_scale_room {m b d R n : ℕ} (mp : 20 ≤ m) (bp : b ≤ m/2-6) (np : 0 < n)
    (large : overhead m n R ≤ 2^b) (tiny : overhead m n R*d*2^b ≤ 2^m) :
    let M := m/2-6
    let l := 2^(m-2)
    d+l+R ≤ 2^m ∧ d*d ≤ l*((2^M)*(2^M)+1) ∧ 2*(max b M+6) ≤ m ∧
      16*d*2^(b+6) ≤ 2^m ∧ R*((M+1)*binSize m b d R n) ≤ 2^m ∧ 8*d*(R+1) ≤ 2^m := by
  let M := m/2-6
  let C := overhead m n R
  have p : 0 < (m+1)*n := Nat.mul_pos (by omega) np
  have linear : 1024*(R+1) ≤ C := by
    have powers : R+1 ≤ (R+1)^3 := by
      calc R+1 = (R+1)^1 := (pow_one _).symm
           _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    calc _ ≤ 1024*(R+1)^3 := Nat.mul_le_mul_left _ powers
         _ ≤ (1024*(R+1)^3)*((m+1)*n) := Nat.le_mul_of_pos_right _ p
         _ = C := by dsimp [C,overhead];ring
  have floor : 1024 ≤ C := (Nat.le_mul_of_pos_right _ (by omega : 0 < R+1)).trans linear
  have head : C*d ≤ 2^m := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^b)).trans tiny
  have ds : d ≤ 2^(m-10) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^10)
    rw [←pow_add,show 10+(m-10)=m by omega]
    exact (Nat.mul_le_mul_right d floor).trans head
  have cap : R ≤ 2^(m-2) := by
    have first : R ≤ C := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans linear)
    exact first.trans (large.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have dl : d ≤ 2^(m-2) := ds.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have four : 4*2^(m-2)=2^m := by change 2^2*2^(m-2)=2^m;rw [←pow_add];congr 1;omega
  refine ⟨by omega,?_,?_,?_,bin_total_cost (by omega) (by omega) large tiny,?_⟩
  · calc d*d ≤ 2^(m-10)*2^(m-10) := Nat.mul_le_mul ds ds
         _ ≤ 2^(m-2)*(2^M*2^M) := by
           rw [←pow_add,←pow_add,←pow_add]
           apply Nat.pow_le_pow_right (by decide)
           dsimp [M];omega
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  · rw [max_eq_right bp];omega
  · rw [pow_add]
    have bound := Nat.mul_le_mul_right (2^b) (Nat.mul_le_mul_right d floor)
    calc 16*d*(2^b*2^6) = 1024*d*2^b := by ring
         _ ≤ C*d*2^b := bound
         _ ≤ _ := tiny
  · have le := Nat.mul_le_mul_right d ((Nat.mul_le_mul_right (R+1) (by decide : 8 ≤ 1024)).trans linear)
    nlinarith only [le,head]

end Green51SharedLines

#print axioms Green51SharedLines.bin_total_cost
#print axioms Green51SharedLines.half_scale_room
