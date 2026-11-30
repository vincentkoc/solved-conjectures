import ThetaFourthMomentPowerBudget
import ThetaSublinearRectangle

/-! Pointwise approximation of the canonical theta sum with a fourth-moment denominator cutoff. -/
namespace Arxiv.«2501.03234».ThetaFourthMomentSublinear
open Real Filter ThetaRectanglePrimeBound ThetaRectangleScales ThetaReciprocalCutoff
open ThetaSublinearRectangle (primes model fixedModel)
open ThetaIntegerRectangle ThetaDiagonalConstant ThetaDivisibleDiagonal ThetaArithmeticRectangle
open scoped Topology
noncomputable section

theorem convergence {a b : ℝ} (ha : 2/3<a) (hb : 0<b) (hab : a+b<1) :
    Tendsto (fun p : ℕ => (S p:ℝ)/p-model a b p) primes (𝓝 0) := by
  let s := min (a-2/3) b/10
  have hs : 0< s := by dsimp [s];positivity
  have first := min_le_left (a-2/3) b
  have second := min_le_right (a-2/3) b
  have h₁ : 1/2+s-a<0 := by dsimp [s];linarith
  have h₂ : (2+3*s-3*a)/4+3*s<0 := by dsimp [s];linarith
  have h₃ : 3*s-b<0 := by dsimp [s];linarith
  have down {v : ℝ} (hv : v<0) : Tendsto (fun p : ℕ => (p:ℝ)^v) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr hv)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have T := ((((down h₁).const_mul 8).add ((down h₂).const_mul 576)).add
    ((down h₃).const_mul 16)).add ((down (sub_neg.mpr hab)).const_mul 2)
  simp only [mul_zero,add_zero] at T
  have R : Tendsto (fun p : ℕ => residual p (cutoff p a) (cutoff p b)) primes (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    rw [eventually_inf_principal]
    filter_upwards [losses hs,T.eventually_lt_const hε,eventually_ge_atTop (3:ℕ)] with p hL hT hp
    intro h
    have hprime : p.Prime := h
    let : Fact p.Prime := ⟨hprime⟩
    have odd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
    rw [Real.dist_eq,sub_zero]
    exact (ThetaFourthMomentPowerBudget.bound odd (by linarith) (by linarith) hb.le
      (by linarith) hL.1 hL.2).trans_lt hT
  have D := (diagonal_second_order.mono_left (show primes≤atTop from inf_le_left)).sub
    (tendsto_const_nhds (x:=diagonalConstant))
  have T' := R.add D
  simp only [sub_self,add_zero] at T'
  apply T'.congr (fun p => ?_)
  unfold ThetaRectanglePrimeBound.residual ThetaSublinearRectangle.model
  ring
theorem fixed_convergence {a b : ℝ} (ha : 2/3<a) (hb : 0<b)
    (hab : a+b<1) :
    Tendsto (fun p : ℕ => (S p:ℝ)/p-fixedModel a b p) primes (𝓝 0) := by
  have H := convergence ha hb hab
  let r := fun p : ℕ => (rational p (cutoff p a) (cutoff p b):ℝ)-
    (fixed p (cutoff p a) (cutoff p b):ℝ)/p
  have hlim := (tendsto_rpow_neg_atTop (show 0<1-(a+b) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have T : Tendsto r atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε,eventually_gt_atTop (1:ℕ)] with p hz hp
    have hp' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    rw [Real.dist_eq,sub_zero]
    apply (rounding (by omega : 0<p) (cutoff p a) (cutoff p b)).trans_lt
    have hC := cells hp (by linarith : 0≤a) (by linarith) hb.le (by linarith)
    rw [Nat.cast_mul] at hC
    apply (div_le_div_of_nonneg_right hC hp'.le).trans_lt
    rw [←rpow_sub_one hp'.ne',show a+b-1= -(1-(a+b)) by ring]
    exact hz
  have L := H.add ((T.mono_left (show primes≤atTop from inf_le_left)).const_mul (8/π^2))
  simp only [mul_zero,add_zero] at L
  apply L.congr (fun p => ?_)
  simp only [model,fixedModel,r,evaluate_eq]
  ring


/-- At most p^(2/3+ε) rational cells, both with exact coefficients and with integer rounding. -/
theorem original {ε : ℝ} (hε : 0<ε) :
    ∃ a b : ℝ, 2/3<a ∧ 0<b ∧ a+b<1 ∧
      (∀ p : ℕ,1<p → ((cutoff p a*cutoff p b:ℕ):ℝ)≤(p:ℝ)^(2/3+ε)) ∧
      Tendsto (fun p : ℕ => (S p:ℝ)/p-model a b p) primes (𝓝 0) ∧
      Tendsto (fun p : ℕ => (S p:ℝ)/p-fixedModel a b p) primes (𝓝 0) := by
  let d := min (1/3:ℝ) ε/4
  have hd : 0<d := by dsimp [d];positivity
  have h₁ := min_le_left (1/3:ℝ) ε
  have h₂ := min_le_right (1/3:ℝ) ε
  have hsum : (2/3+d)+d<1 := by dsimp [d];linarith
  refine ⟨2/3+d,d,by linarith,hd,hsum,?_,convergence (by linarith) hd hsum,
    fixed_convergence (by linarith) hd hsum⟩
  intro p hp
  apply (cells hp (by linarith : (0:ℝ)≤2/3+d) (by linarith) hd.le (by linarith)).trans
  apply rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤p by omega))
  dsimp [d];linarith

#print axioms convergence
#print axioms fixed_convergence
#print axioms original
end
end Arxiv.«2501.03234».ThetaFourthMomentSublinear
