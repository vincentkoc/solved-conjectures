import Green32GapScaleErrors
import Green32GapExponentialEstimate

/-! # A uniform lower-tail cost on the logarithmic scale -/

namespace Green32PolynomialGapCosts

open Finset Real Green32DilateMaxGapCertificate Green32DilateParameterScales
open Filter
open scoped Classical Topology

noncomputable def cost (c x : ℝ) :=
  80*(2*x)^9*exp (-(1-c)*x)*exp (40/x^2)+exp (242/x^2)

theorem lower (I : Finset (ZMod p)) [Fact p.Prime] (nz : ∀ d∈I,d≠0) (present : I.Nonempty)
    {L k J : ℕ} {c x : ℝ} (xp : 0<x) (jr : x≤J) (twice : (J:ℝ)≤2*x)
    (mass : exp x=(k:ℝ)*I.card) (big : 20*J^4≤k) (sq : k^2≤p) (lp : 0<L)
    (width : L≤4*k*J) (scaled : (L:ℝ)*k/p≤c*x) : 1 ≤ chance I L k*cost c x := by
  have jp : 0<J := by exact_mod_cast xp.trans_le jr
  have jm := Nat.one_le_pow 4 _ jp
  have kp : 1<k := by omega
  have room := Green32DilateParameterScales.room jp big sq width
  have cut : J^4<p := by nlinarith only [sq,big,jm]
  have small := cell_size kp sq
  let u : ℝ := (L:ℝ)*k/((p-L-k:ℕ):ℝ)
  let a : ℝ := (((2*(J^4)+1)^2+1:ℕ):ℝ)/((I.card:ℝ)*(p/L:ℕ))
  let h : ℝ := height L k J
  have expbound := Green32GapExponentialEstimate.bound I nz present lp (by omega : 2*L+k<p) small cut
  change 1 ≤ chance I L k*(a*exp u+exp (h*k/p+2*(u-(L:ℝ)*k/p))) at expbound
  obtain ⟨e,f⟩ := Green32GapScaleErrors.exponents jp big sq width
  have mic : 1/(J:ℝ)^2 ≤ 1/x^2 := one_div_le_one_div_of_le (sq_pos_of_pos xp) (by gcongr)
  have unc : u-(L:ℝ)*k/p ≤ 40/x^2 := by
    dsimp [u]; exact e.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos xp) (by gcongr))
  have hcost : h*k/p+2*(u-(L:ℝ)*k/p) ≤ 242/x^2 := by
    have ht := f.trans (show 162/(J:ℝ)^2 ≤ 162/x^2 from div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos xp) (by gcongr))
    change h*k/p ≤ 162/x^2 at ht
    simp only [div_eq_mul_inv] at ht unc ⊢
    linarith only [ht,unc]
  have aa := Green32GapScaleErrors.menu_cost jp big sq lp width (card_pos.mpr present)
  have ak : a ≤ 80*(2*x)^9/exp x := by
    rw [mass];apply aa.trans;gcongr
  have du : u ≤ c*x+40/x^2 := by linarith only [unc,scaled]
  apply expbound.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (exp_le_exp.mpr hcost)) (by unfold chance;positivity))
  calc
    a*exp u ≤ (80*(2*x)^9/exp x)*exp (c*x+40/x^2) :=
      mul_le_mul ak (exp_le_exp.mpr du) (exp_pos _).le (by positivity)
    _ = _ := by
      rw [exp_add,div_eq_mul_inv,←exp_neg]
      have e' : exp (-x)*exp (c*x)=exp (-(1-c)*x) := by rw [←exp_add];congr 1;ring
      rw [←e'];ring

theorem limit {c : ℝ} (hc : c<1) : Filter.Tendsto (cost c) Filter.atTop (nhds 1) := by
  have small := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 9 (1-c) (by linarith)
  have pol : Filter.Tendsto (fun x : ℝ => 80*(2*x)^9*exp (-(1-c)*x)) Filter.atTop (nhds 0) := by
    convert (tendsto_const_nhds (x := (80*2^9:ℝ))).mul small using 1 <;> norm_num
    ext x; ring
  have zero : Filter.Tendsto (fun x : ℝ => (x^2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  have tail (b : ℝ) : Filter.Tendsto (fun x : ℝ => exp (b/x^2)) Filter.atTop (nhds 1) := by
    simpa [div_eq_mul_inv, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp (by simpa using (tendsto_const_nhds (x := b)).mul zero)
  unfold cost
  simpa only [zero_mul,zero_add] using (pol.mul (tail 40)).add (tail 242)

end Green32PolynomialGapCosts

#print axioms Green32PolynomialGapCosts.lower
#print axioms Green32PolynomialGapCosts.limit
