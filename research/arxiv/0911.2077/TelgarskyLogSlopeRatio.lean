import TelgarskySlopeShape

/-! Compare the exact logarithmic shape with the slopes of the original binomial and Gaussian tails. -/

set_option pp.fullNames true

open ProbabilityTheory

namespace Arxiv.«0911.2077».UpperHalf

noncomputable def prefixSlope (k : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ) * ((2*k).choose k : ℝ) * p^(k-1) * (1-p)^k

noncomputable def slopeNorm (k : ℕ) : ℝ :=
  Real.pi * (k : ℝ) * ((2*k).choose k : ℝ)^2 / (4^k : ℝ)^2

theorem positive_slopes (k : ℕ) (hk : 0 < k) {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    0 < prefixSlope k p ∧ 0 < normalSlope k p := by
  have hc : 0 < ((2*k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ 2*k by omega)
  have hq : 0 < 1-p := sub_pos.mpr hu
  constructor
  · unfold prefixSlope; positivity
  · unfold normalSlope gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    positivity

theorem slope_log_identity (k : ℕ) (hk : 0 < k) {d : ℝ} (hd : 0 < d) (hu : d < 1/2) :
    let p := 1/2+d
    2 * Real.log (prefixSlope k p / normalSlope k p) =
      Real.log (slopeNorm k) + 2 * slopeShape k d := by
  let p : ℝ := 1/2+d
  let v := p*(1-p)
  let g := normalSlope k p
  let b := prefixSlope k p
  let E := Real.exp (-(score k p)^2)
  have hp : 0 < p := by dsimp [p]; linarith
  have hu' : p < 1 := by dsimp [p]; linarith
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hu')
  have hC : 0 < ((2*k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ 2*k by omega)
  have hN : 0 < slopeNorm k := by unfold slopeNorm; positivity
  obtain ⟨hb₀,hg₀⟩ := positive_slopes k hk hp hu'
  have hb : p*b = (k : ℝ) * ((2*k).choose k : ℝ) * v^k := by
    dsimp only [v,b,prefixSlope]
    rw [mul_pow,show p^k = p*p^(k-1) by rw [←pow_succ',Nat.sub_add_cancel hk]]
    ring
  have hg : g^2 * (16*Real.pi*v^3) = (k : ℝ) * E := gaussian_slope_squared k hp hu'
  have hpow : (4*v)^(2*k+3) = 64*(4^k : ℝ)^2*(v^k)^2*v^3 := by
    rw [pow_add,show 2*k=k*2 by omega,pow_mul,mul_pow]
    ring
  have he : 0 < E := Real.exp_pos _
  have hg' : g ≠ 0 := hg₀.ne'
  have hid : (b/g)^2 = slopeNorm k * (4*v)^(2*k+3) / ((2*p)^2*E) := by
    unfold slopeNorm
    rw [hpow,div_pow]
    field_simp [hg',he.ne',hp.ne']
    have h := congrArg (fun x : ℝ => x * 4 * E) (congrArg (fun x : ℝ => x^2) hb)
    try dsimp only at h
    have h' := congrArg (fun x : ℝ => x * 4 * (k : ℝ) * ((2*k).choose k : ℝ)^2 * (v^k)^2) hg
    try dsimp only at h'
    nlinarith only [h,h']
  have hlog := congrArg Real.log hid
  conv_lhs at hlog => rw [Real.log_pow]
  conv_rhs at hlog =>
    rw [Real.log_div (mul_pos hN (pow_pos (by positivity) _)).ne' (mul_pos (sq_pos_of_pos (by positivity)) he).ne',
      Real.log_mul hN.ne' (by positivity),Real.log_pow,Real.log_mul (by positivity) he.ne',Real.log_pow]
  have hE : Real.log E = -(score k p)^2 := Real.log_exp _
  have hs : (score k p)^2 = 2*(k : ℝ)*(4*d^2)/(1-4*d^2) := by
    rw [score_square k hp hu',show p-1/2=d by dsimp [p];ring]
  rw [hE,hs,show 4*v=1-4*d^2 by dsimp [v,p];ring,show 2*p=1+2*d by dsimp [p];ring] at hlog
  push_cast at hlog
  change 2 * Real.log (b/g) = _
  unfold slopeShape
  rw [hlog]
  ring

#print axioms Arxiv.«0911.2077».UpperHalf.slope_log_identity

end Arxiv.«0911.2077».UpperHalf
