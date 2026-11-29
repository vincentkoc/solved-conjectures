import Green33PrimeHyperbolaCovers

/-! Converting counts normalized at the multiplicative period p−1 to counts
normalized at the prime field order p. -/

open Filter
open scoped Topology

namespace Green33Hyperbola

variable {N : ℕ → ℕ+} (grow : Tendsto (fun n => (N n).val) atTop atTop)

include grow

private theorem field_over_period :
    Tendsto (fun n => ((N n:ℝ)+1)/(N n)) atTop (𝓝 1) := by
  have one := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow).const_div_atTop (1:ℝ)
  have lim := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).add one
  simp only [add_zero] at lim
  refine lim.congr (fun n => ?_)
  change 1+1/(N n:ℝ)=_
  rw [add_div,div_self (by positivity : (N n:ℝ) ≠ 0)]

/-- Either field-size convention gives the same limit after square-root normalization. -/
theorem sqrt_normalization (w : ℕ → ℝ) (r : ℝ) :
    Tendsto (fun n => w n/Real.sqrt (N n)) atTop (𝓝 r) ↔
      Tendsto (fun n => w n/Real.sqrt ((N n:ℝ)+1)) atTop (𝓝 r) := by
  have f := (field_over_period grow).sqrt
  simp only [Real.sqrt_one] at f
  have split (n : ℕ) : Real.sqrt (((N n:ℝ)+1)/(N n))=
      Real.sqrt ((N n:ℝ)+1)/Real.sqrt (N n) := Real.sqrt_div (by positivity) _
  constructor
  · intro h
    have lim := h.div f (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at lim
    refine lim.congr (fun n => ?_)
    change w n/Real.sqrt (N n)/Real.sqrt (((N n:ℝ)+1)/(N n)) = _
    rw [split]
    field_simp
  · intro h
    have lim := h.mul f
    rw [mul_one] at lim
    refine lim.congr (fun n => ?_)
    rw [split]
    field_simp

theorem order_normalization (w : ℕ → ℝ) (r : ℝ) :
    Tendsto (fun n => w n/(N n)) atTop (𝓝 r) ↔
      Tendsto (fun n => w n/((N n:ℝ)+1)) atTop (𝓝 r) := by
  have f := field_over_period grow
  constructor
  · intro h
    have lim := h.div f (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at lim
    refine lim.congr (fun n => ?_)
    change w n/(N n)/(((N n:ℝ)+1)/(N n)) = _
    field_simp
  · intro h
    have lim := h.mul f
    rw [mul_one] at lim
    refine lim.congr (fun n => ?_)
    field_simp

end Green33Hyperbola

#print axioms Green33Hyperbola.sqrt_normalization
#print axioms Green33Hyperbola.order_normalization
