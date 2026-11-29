import Green53HeavyCoordinateMass

/-! # Dimension-independent constants for the heavy and light thresholds -/

open scoped Pointwise

namespace Green53HeavyBasisWindows

theorem heavy_cutoff (m W n h U : ℕ) (up : 0<U)
    (mass : (2*m*W*U^2+1)*h ≤ W*n) :
    2*m*h ≤ ((n.sqrt+1)/U+1)^2 := by
  by_cases wz:W=0
  · simp [wz] at mass
    simp [mass]
  have wp : 0<W := Nat.pos_of_ne_zero wz
  have small : (2*m*h*U^2)*W ≤ n*W := by
    calc
      _ = (2*m*W*U^2)*h := by ring
      _ ≤ (2*m*W*U^2+1)*h := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ W*n := mass
      _ = _ := by ring
  have hm := Nat.le_of_mul_le_mul_right small wp
  let T := (n.sqrt+1)/U+1
  have ran : n.sqrt+1 ≤ U*T := by
    have rest := Nat.mod_add_div (n.sqrt+1) U
    have lt := Nat.mod_lt (n.sqrt+1) up
    dsimp [T]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have bound : (2*m*h)*U^2 ≤ T^2*U^2 := by
    calc
      _ ≤ n := hm
      _ ≤ (n.sqrt+1)^2 := (Nat.lt_succ_sqrt' n).le
      _ ≤ (U*T)^2 := Nat.pow_le_pow_left ran _
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right bound (pow_pos up _)

theorem light_cutoff (M D q a U : ℕ) (up : 0<U) :
    (a/U+1)+M*(D*(q+a/(M*D*U+1))) ≤ (M*D*q+1)+2*(a/U) := by
  let A := M*D*U+1
  have scaled : (M*D*(a/A))*U ≤ a := by
    calc
      _ = (M*D*U)*(a/A) := by ring
      _ ≤ A*(a/A) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = (a/A)*A := by ring
      _ ≤ a := Nat.div_mul_le_self _ _
  have width := (Nat.le_div_iff_mul_le up).mpr scaled
  change (a/U+1)+M*(D*(q+a/A)) ≤ _
  rw [Nat.mul_add,Nat.mul_add]
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  omega
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.heavy_cutoff
#print axioms Green53HeavyBasisWindows.light_cutoff
