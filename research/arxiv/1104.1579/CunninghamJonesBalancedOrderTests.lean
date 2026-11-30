import CunninghamJonesRegularBaseRows

/-! Balancing the two exponent lengths and the one-generator order test. -/
namespace CunninghamChain.JonesOrderGrid
open Real
open scoped Classical
noncomputable section

theorem balanced_row {m L X : ℕ} (six : 6 ≤ m) (size : m ≤ 2^L) (parity : m%4=2)
    (pos : 1 ≤ L) (hx : 1 ≤ X) (range : L^3 ≤ X^2) :
    (primeWeight (regularRow m X):ℝ) ≤ 152*(X:ℝ)^(6/7:ℝ)*(L:ℝ)^(5/7:ℝ) := by
  let A := (X:ℝ)^(1/7:ℝ)
  let B := (L:ℝ)^(1/7:ℝ)
  have a1 : 1 ≤ A := one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have b1 : 1 ≤ B := one_le_rpow (by exact_mod_cast pos) (by norm_num)
  have ap := zero_lt_one.trans_le a1
  have bp := zero_lt_one.trans_le b1
  have a7 : A^7=(X:ℝ) := by
    dsimp [A];rw [←rpow_mul_natCast (Nat.cast_nonneg X)];norm_num
  have b7 : B^7=(L:ℝ) := by
    dsimp [B];rw [←rpow_mul_natCast (Nat.cast_nonneg L)];norm_num
  have bs : B^3 ≤ A^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ)≠0) (by positivity)
    rw [pow_right_comm B 3 7,pow_right_comm A 2 7,b7,a7]
    exact_mod_cast range
  let r := A^2*B^4
  let s := A^2/B^3
  let h := A^3/B
  have r1 : 1 ≤ r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ a1) (one_le_pow₀ b1)
  have s1 : 1 ≤ s := (one_le_div (pow_pos bp 3)).mpr bs
  have h1 : 1 ≤ h := (one_le_div bp).mpr (calc
    B = B^1 := (pow_one B).symm
    _ ≤ B^3 := pow_le_pow_right₀ b1 (by decide)
    _ ≤ A^2 := bs
    _ ≤ A^3 := pow_le_pow_right₀ a1 (by decide))
  let R := ⌈r⌉₊
  let S := ⌈s⌉₊
  let H := ⌈h⌉₊
  have cut : X ≤ (R+1)*(S+1)*H := by
    have re : (X:ℝ) ≤ ((R:ℝ)+1)*(S+1)*(H:ℝ) := by
      calc
        (X:ℝ) = r*s*h := by rw [←a7];dsimp [r,s,h];field_simp
        _ ≤ _ := by
          have a := Nat.le_ceil r
          have b := Nat.le_ceil s
          have c := Nat.le_ceil h
          gcongr <;> linarith
    exact_mod_cast re
  have bound : (primeWeight (regularRow m X):ℝ) ≤
      2*(L:ℝ)*(H:ℝ)^2+((R:ℝ)+1)*((S:ℝ)+1)*(4*(R+(L:ℝ)*S)) := by
    exact_mod_cast regular_row_weight six size parity cut
  have ceil (v : ℝ) (v1 : 1 ≤ v) : (⌈v⌉₊:ℝ) ≤ 2*v :=
    (Nat.ceil_lt_add_one (by linarith : 0≤v)).le.trans (by linarith)
  have rr : (R:ℝ) ≤ 2*r := ceil r r1
  have ss : (S:ℝ) ≤ 2*s := ceil s s1
  have hh : (H:ℝ) ≤ 2*h := ceil h h1
  have ra : (R:ℝ)+1 ≤ 3*r := by linarith
  have sa : (S:ℝ)+1 ≤ 3*s := by linarith
  have a6 : A^6=(X:ℝ)^(6/7:ℝ) := by
    dsimp [A];rw [←rpow_mul_natCast (Nat.cast_nonneg X)];norm_num
  have b5 : B^5=(L:ℝ)^(5/7:ℝ) := by
    dsimp [B];rw [←rpow_mul_natCast (Nat.cast_nonneg L)];norm_num
  calc
    _ ≤ _ := bound
    _ ≤ 2*(L:ℝ)*(2*h)^2 + (3*r)*(3*s)*(4*(2*r+(L:ℝ)*(2*s))) := by gcongr
    _ = _ := by rw [←a6,←b5,←b7];dsimp [r,s,h];field_simp;ring

#print axioms balanced_row
end
end CunninghamChain.JonesOrderGrid
