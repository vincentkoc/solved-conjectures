import Green33TranslatedDerivative
import Green33SquareDerivativeScale

/-! A nonzero curvature scale for integer combinations of square-root samples. -/
namespace Green33PolynomialCurvature
open Polynomial Finset Filter
open scoped Topology Classical

/-- The weighted sum annihilates the constant offset. Its absolute value
times √v has a strictly positive finite limit along all translations v. -/
theorem weighted_curvature (A:ℝ[X]) (m:ℕ) (mp:0<m) (deg:A.natDegree=2*m+1) (lc:0<A.leadingCoeff)
    (L:ℕ) (S:Finset ℕ) (size:S.card=m+2) (bounded:∀ i∈S,i≤L) :
    ∃ w:ℕ→ℤ,(∑ i∈S,w i)=0 ∧ ∃ K:ℝ,0<K ∧ Tendsto
      (fun v:ℕ=>Real.sqrt (v:ℝ)*|∑ i∈S,(w i:ℝ)*Real.sqrt (A.eval ((v:ℝ)+i))|) atTop (𝓝 K) := by
  let r:=m+1
  obtain ⟨w,D,dn,zero,read⟩:=translated_derivative r L (Nat.succ_pos _) S size bounded
  obtain ⟨K,kp,lim⟩:=critical_scale A m mp deg lc
  let Z (v:ℕ):ℝ:=∑ i∈S,(w i:ℝ)*Real.sqrt (A.eval ((v:ℝ)+i))
  let F:=sqrtDerivative A
  let W:ℝ:=(D:ℝ)/(r.factorial:ℝ)
  have wn:W≠0:=div_ne_zero (by exact_mod_cast dn) (by positivity)
  have far:= (A.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by omega)) lc.le).eventually_gt_atTop 0
  obtain ⟨N,pos⟩:=eventually_atTop.mp far
  let Good (v:ℕ) (x:ℝ):Prop:=x∈Set.Icc (v:ℝ) (v+L) ∧ Z v=W*F r x
  have exist:∀ᶠ v:ℕ in atTop,∃ x,Good v x:=by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop N] with v late
    obtain ⟨x,inX,e⟩:=read v F (fun j _ y yv=>sqrtDerivative_step A j y (pos _ (late.trans yv.1)))
    refine ⟨x,inX,?_⟩
    simp only [F,sqrtDerivative_zero] at e
    dsimp [Z,W,F];field_simp
    linarith only [e]
  let x (v:ℕ):ℝ:=if h:∃ x,Good v x then h.choose else v
  have choice:∀ᶠ v:ℕ in atTop,Good v (x v):=exist.mono fun v hv=>by simp [x,hv,hv.choose_spec]
  have xb:Tendsto x atTop atTop:=tendsto_atTop_mono' atTop (choice.mono fun v h=>h.1.1) tendsto_natCast_atTop_atTop
  have ratio:Tendsto (fun v:ℕ=>x v/(v:ℝ)) atTop (𝓝 1):=by
    have hi:= (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_natCast_atTop_atTop.const_div_atTop (L:ℝ))
    rw [add_zero] at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    · filter_upwards [choice,eventually_ge_atTop (1:ℕ)] with v h vp
      exact (one_le_div (by exact_mod_cast vp)).mpr h.1.1
    · filter_upwards [choice,eventually_ge_atTop (1:ℕ)] with v h vp
      have vr:0<(v:ℝ):=by exact_mod_cast vp
      simpa [add_div,vr.ne'] using div_le_div_of_nonneg_right h.1.2 vr.le
  have normlim:= ((lim.comp xb).const_mul (W^2)).div ratio (by norm_num : (1:ℝ)≠0)
  rw [div_one] at normlim
  have squares:Tendsto (fun v:ℕ=>(v:ℝ)*(Z v)^2) atTop (𝓝 (W^2*K)):=by
    apply normlim.congr'
    filter_upwards [choice,eventually_ge_atTop (1:ℕ)] with v h vp
    have vr:0<(v:ℝ):=by exact_mod_cast vp
    have xr:0<x v:=vr.trans_le h.1.1
    change W^2*(x v*(F r (x v))^2)/(x v/(v:ℝ))=(v:ℝ)*(Z v)^2
    rw [h.2];field_simp
  refine ⟨w,zero,Real.sqrt (W^2*K),Real.sqrt_pos.mpr (mul_pos (sq_pos_of_ne_zero wn) kp),?_⟩
  simpa only [Function.comp_def,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq_eq_abs,Z] using
    (Real.continuous_sqrt.tendsto _).comp squares

#print axioms weighted_curvature
end Green33PolynomialCurvature
