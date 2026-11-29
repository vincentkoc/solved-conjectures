import ThetaRawReturnEnvelope

/-! Fractional cylinder moments with arbitrarily small exponential cost per deficit in the exponent. -/
noncomputable section
open Set Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaParabolicCylinderPressure
open ThetaPrefixCylinderMoment ThetaPrefixEndpointMoment ThetaPrefixDigitCells ThetaPrefixWordMass
open ThetaInducedPrefixDensity ThetaDiscountedReturns ThetaReturnLaplaceLoss ThetaReturnResolvent ThetaRawReturnEnvelope

private theorem linear_mono {f g : ℝ → ℝ} {u v : ℝ} (K : ℕ) (a : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (h : ∀ y ∈ Icc (0 : ℝ) 1, u*f y ≤ v*g y) :
    u*raw K a f x ≤ v*raw K a g x := by
  unfold raw
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro d _
  have he := mul_le_mul_of_nonneg_left (h _ (ThetaPrefixEndpointMoment.point_mem d hx))
    (Real.rpow_nonneg (sq_nonneg (point d x)) a)
  linarith only [he]

theorem finite_pressure {ε δ : ℝ} (hε : 0 < ε) (hd : 0 < δ) (ht : δ ≤ 1/4)
    (h : ∀ L K : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, table L K (discounted δ (ε*δ) x) ≤ 1)
    (K t : ℕ) : (∑ w : Word K t, (len (cell w))^(1-δ)) ≤
      ((2 : ℝ)^(1-δ)*(1-exp (-(ε*δ)))⁻¹)*exp ((ε*δ)*(t : ℝ)) := by
  let z := exp (-(ε*δ))
  let a := 1-δ
  have hrate := mul_pos hε hd
  have hz : 0 < z := exp_pos _
  have hz' : z < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hrate)
  have ha : 0 ≤ a := by dsimp [a]; linarith only [ht]
  let C := (2 : ℝ)^a*(1-z)⁻¹
  have hi (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      z^n*((raw K a)^[n] (fun _ => 1) x) ≤ (2 : ℝ)^a*envelope a z n x := by
    induction n generalizing x with
    | zero =>
      have hρ := rho_bounds hx
      have hbase : 1 ≤ (2*rho x)^a := one_le_rpow (by linarith) ha
      rw [mul_rpow (by norm_num) (by linarith only [hρ.1] : 0 ≤ rho x)] at hbase
      simpa only [Nat.zero_add,pow_zero,mul_one,Function.iterate_zero_apply,envelope,sum_range_one,one_mul,shell,
        ThetaNeutralReturnRun.jac,ThetaNeutralReturnRun.point,ThetaNeutralReturnRun.den,Nat.cast_zero,
        zero_mul,add_zero,div_one,sub_sub_cancel,inv_one,one_pow] using hbase
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ]
      have hraw := linear_mono K a hx (u := z^n) (v := (2 : ℝ)^a)
        (f := (raw K a)^[n] (fun _ => 1)) (g := envelope a z n) (fun y hy => ih hy)
      have h₁ := mul_le_mul_of_nonneg_left hraw hz.le
      have h₂ := mul_le_mul_of_nonneg_left (dominates hε hd ht h n K hx) (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a)
      change 2^a*(z*raw K a (envelope a z n) x) ≤ 2^a*envelope a z (n+1) x at h₂
      linarith only [h₁,h₂]
  have H {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      (raw K a)^[t] (fun _ => 1) x ≤ C*exp ((ε*δ)*(t : ℝ)) := by
    have he := (hi t hx).trans (mul_le_mul_of_nonneg_left (bounded ha hz.le hz' hx t) (rpow_nonneg (by norm_num) a))
    have invz : z^t = (exp ((ε*δ)*(t : ℝ)))⁻¹ := by
      dsimp only [z]
      rw [← exp_nat_mul,← exp_neg]
      congr 1
      ring
    rw [invz] at he
    exact (div_le_iff₀ (exp_pos _)).mp (by simpa only [div_eq_mul_inv,mul_comm] using he)
  have h0 := H (x := 0) (by norm_num)
  have h1 := H (x := 1) (by norm_num)
  exact (length_sum K t a).trans (by linarith only [h0,h1])

theorem pressure (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ K t : ℕ, (∑ w : Word K t, (len (cell w))^(1-δ)) ≤ C*exp ((ε*δ)*(t : ℝ)) := by
  obtain ⟨δ,hd,ht,h⟩ := discount ε hε
  have hz : exp (-(ε*δ)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hε hd))
  exact ⟨δ,hd,ht,_,mul_pos (rpow_pos_of_pos (by norm_num) _) (inv_pos.mpr (sub_pos.mpr hz)),finite_pressure hε hd ht h⟩

#print axioms pressure
end Arxiv.«2501.03234».ThetaParabolicCylinderPressure
