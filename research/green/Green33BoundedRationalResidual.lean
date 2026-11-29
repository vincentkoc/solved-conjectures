import Green33ExactModelGrid

/-! An exact population on the rational grid at any nonzero amplitude
bounds the unsquared residual uniformly at every compatible index. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum
open scoped Classical Topology
variable {K:Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

private theorem square_error (t x c:ℝ) (tp:1≤t) (ct:c≤t) (near:|x-t|≤c/t) :
    |t^2-x^2|≤3*c := by
  have pos:0<t:=by linarith
  have small:|x-t|≤1:=near.trans ((div_le_one pos).mpr ct)
  have xb:=abs_le.mp small
  have sup:|t+x|≤3*t:=abs_le.mpr ⟨by linarith,by linarith⟩
  have err:=mul_le_mul_of_nonneg_left sup (abs_nonneg (x-t))
  have wt:|x-t| * t≤c:=(le_div_iff₀ pos).mp near
  rw [show t^2-x^2=(t-x)*(t+x) by ring,abs_mul,abs_sub_comm t x]
  linarith only [err,wt]

theorem bounded_residual (half:∀ z:K,∃ u,u+u=z) (odd:Odd (Fintype.card K)) (non:1<Fintype.card K)
    (H:ℕ) (S:Finset (Freq K)) (k:ℕ→ℕ) (large:Tendsto k atTop atTop)
    (F:ℚ[X]) (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0))
    (y:K→ℤ) (integer:∀ x,mask (pattern S) x=(y x:ℂ)) :
    ∃ C:ℝ,∀ᶠ n:ℕ in atTop,compatible K half H (k n) S →
      |(k n:ℝ)-((F.eval (n:ℚ):ℚ):ℝ)^2|≤C := by
  have bit (j:Freq K):pattern S j=1 ∨ pattern S j= -1:=by simp only [pattern];split_ifs <;> simp
  obtain ⟨a,an⟩:∃ a:K,y a≠0:=by
    by_contra! zero
    have sq:=(integral_mask_moments _ bit y integer).2
    simp only [zero,zero_pow (by decide : 2≠0),sum_const_zero] at sq
    have h:(1:ℤ)<Fintype.card K:=by exact_mod_cast non
    nlinarith
  let c:ℝ:=Fintype.card (Freq K)*(((H:ℝ)+6)/2)
  have root:Tendsto (fun n=>Real.sqrt (k n)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  refine ⟨3*c,?_⟩
  filter_upwards [rational_grid_readout half odd H S k large F model y integer,root.eventually_ge_atTop 1,
    root.eventually_ge_atTop c] with n obs big high hit
  obtain ⟨z,_,fixed,near⟩:=obs hit a
  let x:ℝ:=((F.eval (n:ℚ):ℚ):ℝ)
  let t:ℝ:=Real.sqrt (k n)
  have eq:(2:ℂ)*z=2*(x:ℂ)*y a+1-(if a=0 then (Fintype.card K:ℂ) else 0):=by
    dsimp [x];split_ifs at fixed ⊢ <;> exact_mod_cast fixed
  have off:=rational_offset S odd half y integer a
  have sub:(z:ℂ)-(t:ℂ)*mask (pattern S) a-mask (offset half S) a=(((x-t)*y a:ℝ):ℂ):=by
    rw [integer];push_cast;linear_combination eq/2-off/2
  change ‖(z:ℂ)-(t:ℂ)*mask (pattern S) a-mask (offset half S) a‖≤c/t at near
  rw [sub,Complex.norm_real,Real.norm_eq_abs,abs_mul] at near
  have one:(1:ℝ)≤|(y a:ℝ)|:=by
    rw [←Int.cast_abs]
    have hp:0 < |y a| := abs_pos.mpr an
    exact_mod_cast (show (1:ℤ)≤|y a| by omega)
  have raw:|x-t|≤c/t:=(le_mul_of_one_le_right (abs_nonneg _) one).trans near
  simpa only [t,Real.sq_sqrt (Nat.cast_nonneg _)] using square_error t x c big high raw

#print axioms bounded_residual
end Green33PolynomialRigidity
