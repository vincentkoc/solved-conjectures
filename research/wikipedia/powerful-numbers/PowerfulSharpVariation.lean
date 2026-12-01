import PowerfulMovingCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The sharp total-variation coefficient for the squarefree part of a powerful number. -/

set_option pp.fullNames true
open Real Finset Filter Asymptotics
open scoped Topology

namespace PowerfulNumbersDensity.SquarefreeLaw

noncomputable def smallParts (x : ℝ) : Set ℕ := ↑(range (⌈x^((2:ℝ)/9)⌉₊+1))

theorem all_cutoffs (H : CountInput) : ∃ M : ℝ, 0<M ∧ ∀ᶠ x : ℝ in atTop,
    |variation x + (B/A)*x^(-(1/6:ℝ))| ≤ M*x^(-(5/18:ℝ)) ∧
    |(observed x (smallParts x)-limiting (smallParts x)) + (B/A)*x^(-(1/6:ℝ))| ≤
      M*x^(-(5/18:ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := H.count_error
  let C := |C₀|+1
  let D := (|B|+C)/A
  let M := 4*D/A+3/A+C/A
  have hA := positive_A H
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 ≤ D := div_nonneg (add_nonneg (abs_nonneg _) hC.le) hA.le
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).eventually_ge_atTop (2*D)
  filter_upwards [eventually_ge_atTop (1:ℝ),grow] with x hx hg
  have hx0 : 0<x := by linarith
  let y := x^((1:ℝ)/18)
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have powId (n : ℕ) : y^n=x^(((1:ℝ)/18)*n) :=
    (Real.rpow_mul_natCast hx0.le _ _).symm
  have h18 : y^18=x := by rw [powId]; norm_num
  have h9 : y^9=x^((1:ℝ)/2) := by rw [powId]; norm_num
  have h6 : y^6=x^((1:ℝ)/3) := by rw [powId]; norm_num
  have h3 : y^3=x^((1:ℝ)/6) := by rw [powId]; norm_num
  have h4 : y^4=x^((2:ℝ)/9) := by rw [powId]; norm_num
  have h5 : y^5=x^((5:ℝ)/18) := by rw [powId]; norm_num
  have hcount : |(Q (y^18):ℝ)-A*y^9-B*y^6| ≤ C*y^3 := by
    rw [h18,h9,h6,h3]
    exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [le_abs_self C₀]) (Real.rpow_nonneg hx0.le _))
  have hsize : D/y^3 ≤ 1/2 := by
    rw [h3, div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)]
    linarith
  have ht := scaled_approximation H hC.le hy hcount hsize
  have hE : cutoff y=smallParts x := by rw [cutoff,smallParts,h4]
  change |variation (y^18)+B/(A*y^3)| ≤ M/y^5 ∧
    |(observed (y^18) (cutoff y)-limiting (cutoff y))+B/(A*y^3)| ≤ M/y^5 at ht
  rw [h18,hE,h3,h5] at ht
  simpa only [rpow_neg hx0.le, div_eq_mul_inv, mul_inv, mul_assoc] using ht

theorem total_variation_rate (H : CountInput) :
    (fun x => variation x + (B/A)*x^(-(1/6:ℝ))) =O[atTop] fun x : ℝ => x^(-(5/18:ℝ)) := by
  obtain ⟨M,_,h⟩ := all_cutoffs H
  apply IsBigO.of_bound M
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with x hx h0
  simpa [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg h0 (-(5/18:ℝ)))] using hx.1

theorem scaled_variation_limit (H : CountInput) :
    Tendsto (fun x : ℝ => x^((1:ℝ)/6)*variation x) atTop (𝓝 (-B/A)) := by
  obtain ⟨M,_,h⟩ := all_cutoffs H
  rw [Metric.tendsto_nhds]
  intro ε hε
  have small := (tendsto_const_nhds (x:=M)).mul
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/9))
  have hlim : Tendsto (fun x : ℝ => M*x^(-(1/9:ℝ))) atTop (𝓝 0) := by simpa using small
  filter_upwards [h, hlim.eventually_lt_const hε,eventually_gt_atTop (0:ℝ)] with x hbound hsmall hx
  have hprod : x^((1:ℝ)/6)*x^(-(1/6:ℝ)) = 1 := by rw [← rpow_add hx]; norm_num
  have hdiff : x^((1:ℝ)/6)*x^(-(5/18:ℝ))=x^(-(1/9:ℝ)) := by rw [← rpow_add hx]; norm_num
  rw [Real.dist_eq]
  calc
    _ = x^((1:ℝ)/6)*|variation x+(B/A)*x^(-(1/6:ℝ))| := by
      have he : x^((1:ℝ)/6)*variation x - (-B/A) =
          x^((1:ℝ)/6)*(variation x+(B/A)*x^(-(1/6:ℝ))) := by
        linear_combination -(B/A)*hprod
      rw [he, abs_mul, abs_of_pos (rpow_pos_of_pos hx _)]
    _ ≤ x^((1:ℝ)/6)*(M*x^(-(5/18:ℝ))) :=
      mul_le_mul_of_nonneg_left hbound.1 (rpow_nonneg hx.le _)
    _ = M*x^(-(1/9:ℝ)) := by rw [mul_left_comm,hdiff]
    _ < ε := hsmall

#print axioms PowerfulNumbersDensity.SquarefreeLaw.all_cutoffs
#print axioms PowerfulNumbersDensity.SquarefreeLaw.total_variation_rate
#print axioms PowerfulNumbersDensity.SquarefreeLaw.scaled_variation_limit

end PowerfulNumbersDensity.SquarefreeLaw
