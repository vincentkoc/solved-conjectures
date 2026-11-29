import Green33FifthWeightedTransfer

/-! Converting the finite bounds to group-order proportions. The
deliberately generous threshold keeps every error uniform over cosets. -/
namespace Green33EvenOrderDefect
open Green33CrossDilation

theorem slice_normalization (k Q A C Y:ℝ) (T:ℕ) (choice:T=2 ∨ T=4) (large:10^36≤k)
    (size:k^2=2*Q+1) (comp:C+A=k)
    (pop: (T:ℝ)*A-k=1 ∨ (T:ℝ)*A-k= -1 ∨ (T:ℝ)*A-k=3 ∨ (T:ℝ)*A-k= -3)
    (roof:((T:ℝ)-1)*Y+2*T*C^2≤((T:ℝ)-1)*(2*(2*Q+16*(k+2))+(k+2)*A)) :
    Y≤6*Q/T+Q/10^8 ∧ |k*A-2*Q/T|≤Q/10^8 := by
  have kp:0≤k:=by linarith
  have scale:=mul_nonneg kp (sub_nonneg.mpr large)
  rw [show C=k-A by linarith] at roof
  rcases choice with rfl|rfl
  · norm_num at pop roof ⊢
    rcases pop with h|h|h|h
    · have eqA:A=(k+(1))/2:=by linarith only [h]
      rw [eqA] at roof ⊢
      exact ⟨by linarith only [roof,size,scale,large],abs_le.mpr ⟨by linarith only [size,scale,large],by linarith only [size,scale,large]⟩⟩
    · have eqA:A=(k+(-1))/2:=by linarith only [h]
      rw [eqA] at roof ⊢
      exact ⟨by linarith only [roof,size,scale,large],abs_le.mpr ⟨by linarith only [size,scale,large],by linarith only [size,scale,large]⟩⟩
    · have eqA:A=(k+(3))/2:=by linarith only [h]
      rw [eqA] at roof ⊢
      exact ⟨by linarith only [roof,size,scale,large],abs_le.mpr ⟨by linarith only [size,scale,large],by linarith only [size,scale,large]⟩⟩
    · have eqA:A=(k+(-3))/2:=by linarith only [h]
      rw [eqA] at roof ⊢
      exact ⟨by linarith only [roof,size,scale,large],abs_le.mpr ⟨by linarith only [size,scale,large],by linarith only [size,scale,large]⟩⟩
  · norm_num at pop roof ⊢
    rcases pop with h|h|h|h
    · have eqA:A=(k+(1))/4:=by linarith only [h]
      rw [eqA] at roof ⊢
      exact ⟨by linarith only [roof,size,scale,large],abs_le.mpr ⟨by linarith only [size,scale,large],by linarith only [size,scale,large]⟩⟩
    · have eqA:A=(k+(-1))/4:=by linarith only [h]
      rw [eqA] at roof ⊢
      exact ⟨by linarith only [roof,size,scale,large],abs_le.mpr ⟨by linarith only [size,scale,large],by linarith only [size,scale,large]⟩⟩
    · have eqA:A=(k+(3))/4:=by linarith only [h]
      rw [eqA] at roof ⊢
      exact ⟨by linarith only [roof,size,scale,large],abs_le.mpr ⟨by linarith only [size,scale,large],by linarith only [size,scale,large]⟩⟩
    · have eqA:A=(k+(-3))/4:=by linarith only [h]
      rw [eqA] at roof ⊢
      exact ⟨by linarith only [roof,size,scale,large],abs_le.mpr ⟨by linarith only [size,scale,large],by linarith only [size,scale,large]⟩⟩

theorem weighted_normalization (k Q M Z U:ℝ) (r:ℕ) (low:r≤1) (big:10^36≤k)
    (size:k^2=2*Q+1) (cap:10^12*M≤k)
    (corr:|Z-2*k^2|≤M*(2*k+5))
    (young:2*10^12*|Z-r*k^2-3*U|≤4*k^2+(10^12)^2*(480*k)) :
    |U-2*density r*Q|≤Q/10^8 := by
  have kp:0≤k:=by linarith
  have large:=mul_nonneg kp (sub_nonneg.mpr big)
  have scale:=mul_le_mul_of_nonneg_right cap (show 0≤2*k+5 by linarith)
  obtain ⟨za,zb⟩:=abs_le.mp corr
  have ua:=le_abs_self (Z-r*k^2-3*U)
  have ub:=neg_le_abs (Z-r*k^2-3*U)
  interval_cases r <;> norm_num [density] at * <;> apply abs_le.mpr <;> constructor <;>
    linarith only [size,big,large,scale,za,zb,young,ua,ub]

#print axioms slice_normalization
#print axioms weighted_normalization
end Green33EvenOrderDefect
