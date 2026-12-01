import Green51BinaryWidthSplit

/-! # Budgets for complementary binary spaces of unequal dimensions -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

private theorem phase_budget {u w d h v q : ℕ} (first : 16*d*w ≤ q)
    (second : 16*h*(u+w) ≤ q) (units : q ≤ 2*v) :
    (2*d*(v*w)+h*(u+w)*q)*4 ≤ v*q := by
  have a := Nat.mul_le_mul_right v first
  have b := (Nat.mul_le_mul_right q second).trans (Nat.mul_le_mul_right q units)
  nlinarith only [a,b]

theorem shared_cost {q u w R d n : ℕ} (split : u*w=q) (low : w^4 ≤ q)
    (a : 2*n*R ≤ w) (b : 2*n*R^3*d ≤ w^3) :
    R*(n*(u+d*R^2*w)) ≤ q := by
  have first := Nat.mul_le_mul_right u a
  have second := Nat.mul_le_mul_right w b
  nlinarith only [split,low,first,second]

theorem quarter_geometry {m b d R n : ℕ} (large : 7 ≤ b) (width : 4*b ≤ m) (np : 0 < n)
    (scaled : 128*n*(R+1)^3 ≤ 2^b) (tiny : 128*n*(R+1)^3*d ≤ (2^b)^3) :
    let w := 2^b
    let u := 2^(m-b)
    let h := 2^(b-6)
    let l := 2^(4*b-2)
    let q := 2^m
    d+l+R ≤ q ∧ d*d ≤ l*(h*h+1) ∧
      (2*d*((q-1)*w)+h*(u+w)*q)*4 ≤ (q-1)*q ∧
      R*(n*(u+d*R^2*w)) ≤ q ∧ 8*d*(R+1) ≤ q := by
  dsimp only
  let w := 2^b
  let u := 2^(m-b)
  let h := 2^(b-6)
  let l := 2^(4*b-2)
  let q := 2^m
  let C := 128*n*(R+1)^3
  have split : u*w=q := by dsimp [u,w,q];rw [←pow_add];congr 1;omega
  have low : w^4 ≤ q := by
    dsimp [w,q];rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have wu : w ≤ u := Nat.pow_le_pow_right (by decide) (by omega : b ≤ m-b)
  have wpos : 0 < w := by dsimp [w];positivity
  have rat : 64*h=w := by
    change 2^6*2^(b-6)=2^b
    rw [←pow_add];congr 1;omega
  have mult : 4*l=(2^b)^4 := by
    change 2^2*2^(4*b-2)=(2^b)^4
    rw [←pow_add,←pow_mul];congr 1;omega
  have w3 : w^3 ≤ w^4 := Nat.pow_le_pow_right wpos (by decide)
  have qlarge : 2 ≤ q := (show 2^1 ≤ 2^m from Nat.pow_le_pow_right (by decide) (by omega))
  have rpos : 0 < (R+1)^3 := by positivity
  have nr : 0 < n*(R+1)^3 := Nat.mul_pos np rpos
  have r3 : R+1 ≤ (R+1)^3 := by
    calc _ = (R+1)^1 := (pow_one _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have one : 128 ≤ C := by dsimp [C];rw [Nat.mul_assoc];exact Nat.le_mul_of_pos_right _ nr
  have r : R+1 ≤ C := by
    apply r3.trans
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have small : 128*d ≤ w^3 := (Nat.mul_le_mul_right d one).trans tiny
  have db : d ≤ 2^(3*b-7) := by
    have bound : 2^7*d ≤ 2^7*2^(3*b-7) := by
      rw [←pow_add,show 7+(3*b-7)=b*3 by omega,pow_mul]
      exact small
    exact Nat.le_of_mul_le_mul_left bound (by decide)
  have dl : d ≤ l := db.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have wl : w ≤ l := Nat.pow_le_pow_right (by decide) (by omega)
  have rl : R ≤ l := (Nat.le_succ _).trans (r.trans (scaled.trans wl))
  have slope_room : d+l+R ≤ q := (by omega : d+l+R ≤ 4*l).trans (mult.le.trans low)
  have freq : d*d ≤ l*(h*h+1) := by
    apply (Nat.mul_le_mul db db).trans
    apply le_trans _ (Nat.mul_le_mul_left l (Nat.le_add_right (h*h) 1))
    dsimp [h,l]
    rw [←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have a : 16*d*w ≤ q := by
    have f := Nat.mul_le_mul_right w small
    nlinarith only [f,low,Nat.zero_le (d*w)]
  have u2 : 16*h*(u+w) ≤ q := by
    have ar := Nat.mul_le_mul_left (16*h) wu
    have eq := congrArg (fun x => x*u) rat
    nlinarith only [ar,eq,split,Nat.zero_le (h*u)]
  have phase := phase_budget a u2 (v := q-1) (by omega)
  have cmp1 : 2*n*R ≤ C := Nat.mul_le_mul
    (Nat.mul_le_mul_right n (by decide : 2 ≤ 128)) ((Nat.le_succ _).trans r3)
  have cmp2 : 2*n*R^3 ≤ C := Nat.mul_le_mul
    (Nat.mul_le_mul_right n (by decide : 2 ≤ 128)) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have cost := shared_cost split low (cmp1.trans scaled) ((Nat.mul_le_mul_right d cmp2).trans tiny)
  have nr8 : 8 ≤ 128*n := (by decide : 8 ≤ 128).trans (Nat.le_mul_of_pos_right _ np)
  have last := (Nat.mul_le_mul_right d (Nat.mul_le_mul nr8 r3)).trans tiny
  have endcap : 8*d*(R+1) ≤ w^3 := by simpa only [Nat.mul_right_comm] using last
  exact ⟨slope_room,freq,phase,cost,endcap.trans (w3.trans low)⟩

end Green51SharedLines

#print axioms Green51SharedLines.shared_cost
#print axioms Green51SharedLines.quarter_geometry
