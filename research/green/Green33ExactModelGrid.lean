import Green33PolynomialDenominatorGrid
import Green33CompatibleModelAccuracy
import Green33RationalMaskSign

/-! In the integral-mask case a rational square-root model is observed
on a fixed grid. The finite Fourier error hence forces exact equality
with the model for every sufficiently late compatible index. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum
open scoped Classical Topology
variable {K:Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem grid_rounding (d q z:ℤ) (dn:d≠0) (v:ℂ) (eq:(d:ℂ)*v=q)
    (near:‖(z:ℂ)-v‖<1/‖(d:ℂ)‖) : d*z=q := by
  have dc:(d:ℂ)≠0:=by exact_mod_cast dn
  have lt:‖((d*z-q:ℤ):ℂ)‖<1:=calc
    _ = ‖((z:ℂ)-v)*d‖ := by push_cast;rw [←eq];ring_nf
    _ = _ := norm_mul ..
    _ < 1 := (lt_div_iff₀ (norm_pos_iff.mpr dc)).mp near
  rw [Complex.norm_intCast,←Int.cast_abs] at lt
  have h:|d*z-q|<(1:ℤ):=by exact_mod_cast lt
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _)))

theorem rational_grid_readout (half:∀ z:K,∃ u,u+u=z) (odd:Odd (Fintype.card K))
    (H:ℕ) (S:Finset (Freq K)) (k:ℕ→ℕ) (large:Tendsto k atTop atTop)
    (F:ℚ[X]) (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0))
    (y:K→ℤ) (integer:∀ x,mask (pattern S) x=(y x:ℂ)) :
    ∀ᶠ n:ℕ in atTop,compatible K half H (k n) S → ∀ a:K,∃ z:ℤ,
      (Fintype.card K:ℤ)∣z+k n ∧
      (2:ℚ)*z=2*F.eval (n:ℚ)*y a+1-(if a=0 then (Fintype.card K:ℚ) else 0) ∧
      ‖(z:ℂ)-(Real.sqrt (k n):ℂ)*mask (pattern S) a-mask (offset half S) a‖≤
        (Fintype.card (Freq K):ℝ)*(((H:ℝ)+6)/2)/Real.sqrt (k n) := by
  obtain ⟨d,dn,P,_,grid⟩:=denominator_grid F
  let D:ℤ:=2*d
  have nz:D≠0:=mul_ne_zero (by decide) dn
  have dp:0<1/‖(D:ℂ)‖:=one_div_pos.mpr (norm_pos_iff.mpr (by exact_mod_cast nz))
  suffices all:∀ a:K,∀ᶠ n:ℕ in atTop,compatible K half H (k n) S → ∃ z:ℤ,
      (Fintype.card K:ℤ)∣z+k n ∧
      (2:ℚ)*z=2*F.eval (n:ℚ)*y a+1-(if a=0 then (Fintype.card K:ℚ) else 0) ∧
      ‖(z:ℂ)-(Real.sqrt (k n):ℂ)*mask (pattern S) a-mask (offset half S) a‖≤
        (Fintype.card (Freq K):ℝ)*(((H:ℝ)+6)/2)/Real.sqrt (k n) by
    filter_upwards [eventually_all.mpr all] with n obs hit a
    exact obs a hit
  intro a
  let f (n:ℕ):ℂ:=((F.eval (n:ℚ):ℚ):ℂ)*y a
  have lim:Tendsto (fun n=>(Real.sqrt (k n):ℂ)*mask (pattern S) a-f n) atTop (𝓝 0):=by
    simpa only [f,integer,sub_mul,zero_mul] using model.mul_const (y a:ℂ)
  filter_upwards [compatible_model_accuracy half H S k large a f lim _ dp] with n obs hit
  obtain ⟨z,dv,close,near⟩:=obs hit
  let e:ℤ:=if a=0 then (Fintype.card K:ℤ) else 0
  let q:ℤ:=2*P.eval (n:ℤ)*y a + d*(1-e)
  have ofst:2*mask (offset half S) a=1-(e:ℂ):=by simpa [e] using rational_offset S odd half y integer a
  have ev:((P.eval (n:ℤ):ℤ):ℂ)=(d:ℂ)*((F.eval (n:ℚ):ℚ):ℂ):=by exact_mod_cast grid n
  have scaled:(D:ℂ)*(f n+mask (offset half S) a)=q:=by
    dsimp [D,f,q];push_cast;rw [ev];linear_combination (d:ℂ)*ofst
  have rounded:=grid_rounding D q z nz _ scaled (by convert near using 1;congr 1;ring)
  have fixed:(2:ℚ)*d*z=2*((P.eval (n:ℤ):ℤ):ℚ)*y a+d*(1-(e:ℚ)):=by exact_mod_cast rounded
  rw [grid] at fixed
  refine ⟨z,dv,?_,close⟩
  have dn':(d:ℚ)≠0:=by exact_mod_cast dn
  apply mul_left_cancel₀ dn'
  have ec:(e:ℚ)=(if a=0 then (Fintype.card K:ℚ) else 0):=by simp [e]
  rw [←ec];linear_combination fixed

#print axioms grid_rounding
#print axioms rational_grid_readout
end Green33PolynomialRigidity
