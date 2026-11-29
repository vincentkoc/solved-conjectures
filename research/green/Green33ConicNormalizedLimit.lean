import Green33MaximalOrders

/-! The two alternatives in the conic certificate have different asymptotic
thresholds. The two-line case loses a factor of two in the direction count. -/

open Filter Green33MaximalOrders
open scoped Topology

namespace Green33AffineSecants

theorem normalize_alternative {p k r d : ℝ} (hp : 0<p) (hd : 0≤d) (hr : 0≤r) (hk : 0≤k)
    (alt : 4*(p+1)≤k^2+8+4*(d+r*k) ∨ p-1≤orderConstant*(k+2*Real.sqrt (d+r*k))^2) :
    let x := k/Real.sqrt p
    let e := d/p+(r/Real.sqrt p)*x
    1-1/p ≤ max (x^2/4+2/p+e) (orderConstant*(x+2*Real.sqrt e)^2) := by
  dsimp only
  have root := Real.sq_sqrt hp.le
  have eq : d/p+(r/Real.sqrt p)*(k/Real.sqrt p)=(d+r*k)/p := by
    rw [div_mul_div_comm,← sq,root,add_div]
  rw [eq,div_pow,root,Real.sqrt_div (by positivity),← mul_div_assoc,← add_div,div_pow,root]
  rcases alt with h|h
  · apply le_max_of_le_left
    apply (mul_le_mul_iff_of_pos_right hp).mp
    field_simp
    nlinarith
  · apply le_max_of_le_right
    rw [← mul_div_assoc]
    apply (mul_le_mul_iff_of_pos_right hp).mp
    field_simp
    simpa only [mul_comm k r] using h

/-- If almost all directions are supplied and almost all points lie on a conic,
counting-scale size forces the cyclic order constant to equal one half. -/
theorem limit_of_alternatives {x y m i : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 (Real.sqrt 2))) (hy : Tendsto y atTop (𝓝 0))
    (hm : Tendsto m atTop (𝓝 0)) (hi : Tendsto i atTop (𝓝 0))
    (bound : ∀ᶠ n in atTop, 1-i n ≤ max ((x n)^2/4+2*i n+(m n+y n*x n))
        (orderConstant*(x n+2*Real.sqrt (m n+y n*x n))^2)) :
    orderConstant=1/2 := by
  have small := hm.add (hy.mul hx)
  simp only [zero_mul,add_zero] at small
  have root := small.sqrt
  rw [Real.sqrt_zero] at root
  have thin := (((hx.pow 2).div_const 4).add (hi.const_mul 2)).add small
  have seed := ((hx.add (root.const_mul 2)).pow 2).const_mul orderConstant
  have final := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hi) (thin.max seed) bound
  have sq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  norm_num [sq] at final
  apply le_antisymm orderConstant_bounds.2
  linarith

end Green33AffineSecants

#print axioms Green33AffineSecants.normalize_alternative
#print axioms Green33AffineSecants.limit_of_alternatives
