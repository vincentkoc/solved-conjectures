import Green33FifthPatternAverage
import Green33FifthMarginTolerance

/-! A squared error in the two-level approximation controls all weighted
translates at once, including the three used by the fifth-dilation certificate. -/
namespace Green33CrossDilation
open Finset
open scoped Classical
variable {G:Type} [Fintype G] [AddCommGroup G]

theorem weighted_transfer (f g:G→ℕ) (r:ℕ) (v:G) (L:ℝ) (pos:0<L) :
    2*L*|(∑ z:G,(g z:ℝ)*f (z+v))-(r:ℝ)*(∑ z:G,(g z:ℝ))-3*weightedBit f g r v| ≤
      (∑ z:G,(g z:ℝ)^2)+L^2*(∑ z:G,((f z:ℝ)-r-3*indicator f r z)^2) := by
  let b (z:G):ℝ:=(f z:ℝ)-r-3*indicator f r z
  let h (z:G):ℝ:=(g z:ℝ)*b (z+v)
  have eq:(∑ z:G,h z)=(∑ z:G,(g z:ℝ)*f (z+v))-(r:ℝ)*(∑ z:G,(g z:ℝ))-3*weightedBit f g r v:=by
    simp only [weightedBit,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro z _;dsimp [h,b];ring
  have tr:=translated (fun z=>b z^2) v
  have bound (z:G):2*L*|h z|≤(g z:ℝ)^2+L^2*b (z+v)^2:=by
    rw [show |h z|=(g z:ℝ)*|b (z+v)| by dsimp only [h]; rw [abs_mul,abs_of_nonneg (by positivity : 0≤(g z:ℝ))]]
    nlinarith only [sq_nonneg ((g z:ℝ)-L*|b (z+v)|),sq_abs (b (z+v)),
      show (L*|b (z+v)|)^2=L^2*b (z+v)^2 by rw [mul_pow,sq_abs]]
  rw [←eq]
  calc
    _ ≤ 2*L*(∑ z:G,|h z|):=mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ z:G,2*L*|h z|:=mul_sum ..
    _ ≤ ∑ z:G,((g z:ℝ)^2+L^2*b (z+v)^2):=sum_le_sum (fun z _=>bound z)
    _ = _:=by rw [sum_add_distrib,←mul_sum,tr]

/-- An explicit cutoff suffices since the available errors grow subquadratically. -/
theorem weighted_accuracy (k Q M Z U:ℝ) (r:ℕ) (small:r≤1) (big:10^30≤k)
    (lo:2*Q+2≤k^2) (hi:k^2≤2*Q+3) (cap:10^10*M≤k)
    (corr:|Z-2*k^2|≤M*(2*k+7))
    (young:2*10^10*|Z-r*k^2-3*U|≤3*k^2+4*k+(10^10)^2*(280*k)) :
    |U-2*density r*Q|≤Q/1000000 := by
  have kp:0≤k:=by linarith
  have large:=mul_nonneg kp (sub_nonneg.mpr big)
  have scale:=mul_le_mul_of_nonneg_right cap (show 0≤2*k+7 by linarith)
  obtain ⟨za,zb⟩:=abs_le.mp corr
  have ua:=le_abs_self (Z-r*k^2-3*U)
  have ub:=neg_le_abs (Z-r*k^2-3*U)
  interval_cases r <;> norm_num [density] at * <;> apply abs_le.mpr <;> constructor <;>
    linarith only [lo,hi,big,large,scale,za,zb,young,ua,ub]

#print axioms weighted_transfer
#print axioms weighted_accuracy
end Green33CrossDilation
