import Green51BinaryMissedTargetLimit

/-! # the row recurrence for a uniformly missed nonzero target -/

open scoped Pointwise

namespace Green51CubicMatrixProfile

theorem missed_next (d n : ℕ) : missed (d+1) (n+1) =
    (missed d (n+1)+((2:ℝ)^(n+1)-2)*missed d n)/(2:ℝ)^(n+1) := by
  have two : 2 ≤ 2^(n+1) := by rw [pow_succ];have := Nat.one_le_two_pow (n := n);omega
  rw [missed,Nat.add_sub_cancel,Nat.cast_sub two,Nat.cast_pow]
  norm_num

theorem row_identity (d n : ℕ) :
    (2:ℝ)^d*missed d (n+1)+((2:ℝ)^n-1)*missed d n=2^n := by
  induction d generalizing n with
  | zero => simp [missed]
  | succ d ih =>
    cases n with
    | zero =>
      have h := ih 0
      rw [missed_next]
      norm_num at h ⊢
      rw [pow_succ]
      linarith only [h]
    | succ n =>
      have h1 := ih (n+1)
      have h0 := ih n
      rw [missed_next,missed_next]
      let B : ℝ := 2^n
      let D : ℝ := 2^d
      let x := missed d (n+1+1)
      let y := missed d (n+1)
      let z := missed d n
      have e1 : D*x+(2*B-1)*y=2*B := by simpa only [D,B,x,y,pow_succ,mul_comm] using h1
      have e0 : D*y+(B-1)*z=B := h0
      have bn : B ≠ 0 := by dsimp [B];positivity
      change (2:ℝ)^(d+1)*((x+(2^(n+1+1)-2)*y)/2^(n+1+1))+
        (2^(n+1)-1)*((y+(2^(n+1)-2)*z)/2^(n+1))=2^(n+1)
      simp only [pow_succ]
      change (D*2)*((x+(B*2*2-2)*y)/(B*2*2))+(B*2-1)*((y+(B*2-2)*z)/(B*2))=B*2
      field_simp [bn]
      linear_combination (norm := ring_nf) e1+(4*B-2)*e0

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.missed_next
#print axioms Green51CubicMatrixProfile.row_identity
