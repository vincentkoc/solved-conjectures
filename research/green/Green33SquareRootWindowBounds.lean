import Green33QuadraticTemplateCounts

/-! Square-root counts in every translated interval for finite families of quadratic templates. -/
namespace Green33UniformSizeWindows
open scoped Classical
open Finset
noncomputable def windowCount (P:ℕ→Prop) (b V:ℕ):ℕ:=((range V).filter fun i=>P (b+i)).card

theorem template_sqrt_count (T U:ℂ) (e:ℤ) (b V:ℕ) (vp:0<V) :
    (windowCount (fun k=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=k) b V:ℝ) ≤ (7+8*‖T‖)*Real.sqrt V := by
  have cap: (windowCount (fun k=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=k) b V:ℝ) ≤
      1+2*(2*(⌈‖T‖*Real.sqrt ((V:ℝ)+1)⌉₊:ℝ)+1):=by exact_mod_cast template_count T U e b V
  have vpos:(1:ℝ) ≤ V:=by exact_mod_cast vp
  have one:=Real.one_le_sqrt.mpr vpos
  have sqrt:Real.sqrt ((V:ℝ)+1) ≤ 2*Real.sqrt V:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [vpos]
  have ceil:=Nat.ceil_lt_add_one (mul_nonneg (norm_nonneg T) (Real.sqrt_nonneg ((V:ℝ)+1)))
  nlinarith only [cap,ceil,one,mul_le_mul_of_nonneg_left sqrt (norm_nonneg T)]

#print axioms template_sqrt_count
end Green33UniformSizeWindows
