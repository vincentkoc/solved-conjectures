import ThetaHardyEndpointPaired
import ThetaResidualMoments

/-! Uniform integrability on the actual prime samples at each fixed positive Hardy excess degree. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyEndpointFourth
open ThetaHardyEndpointIdentification ThetaHardyEndpointPaired ThetaHardyPowerPrimeLaw
open ThetaHardyPowerReflection ThetaSignedHardyPower ThetaPrimeLaw ThetaCharacterPrimeMeans
open ThetaDiagonalConstant ThetaNaturalPrimeMeans

lemma bounded_moment {d : ℝ} (hd : 0 < d) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ,p.Prime → |moment p d| ≤ B := by
  obtain ⟨K,hK⟩ := ThetaHardyPowerPeriods.uniform hd zero_lt_one
  let H := K+1
  let f := ThetaHardyPowerPeriods.periodic H d
  obtain ⟨P,hP⟩ := eventually_atTop.mp ((eventually_gt_atTop 2).and (hK H (Nat.le_succ K) (Nat.succ_pos _)))
  let A := ∑ p ∈ range P, |moment p d|
  let D := ∑ n ∈ range H.factorial, |f n|
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => abs_nonneg _)
  have hD : 0 ≤ D := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨A+D+1,by linarith,?_⟩
  intro p hp
  by_cases h : p < P
  · have a : |moment p d| ≤ A := single_le_sum (f:=fun p => |moment p d|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    linarith
  · obtain ⟨p2,e⟩ := hP p (Nat.le_of_not_gt h)
    have err : |moment p d-f p| < 1 := e hp (hp.eq_two_or_odd.resolve_left (by omega))
    have a : |f (p%H.factorial)| ≤ D := single_le_sum (f:=fun n => |f n|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.mod_lt _ (Nat.factorial_pos _)))
    rw [show f (p%H.factorial)=f p from factorial_period H d p] at a
    have t := abs_sub_le (moment p d) (f p) 0
    simp only [sub_zero] at t
    linarith

lemma prime_mono {f g : ℕ → ℝ} (h : ∀ p : ℕ,p.Prime → f p ≤ g p) (X : ℕ) : primeMean f X ≤ primeMean g X :=
  div_le_div_of_nonneg_right (sum_le_sum (fun p hp => h p (Nat.prime_of_mem_primesLE hp))) (Nat.cast_nonneg _)

theorem fourth (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0 < d) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,primeMean (fun p => error d p^4) X ≤ D := by
  obtain ⟨B,hB,hM⟩ := bounded_moment hd
  let L := B+|diagonalConstant|+|center d|
  have pos : 0 ≤ L := by dsimp [L];positivity
  have bound (p : ℕ) (hp : p.Prime) : |error d p| ≤ |residual p|+L := by
    unfold error original
    have v := abs_sub (moment p d-(residual p-diagonalConstant)) (center d)
    have w := abs_sub (moment p d) (residual p-diagonalConstant)
    have z := abs_sub (residual p) diagonalConstant
    dsimp [L];linarith only [v,w,z,hM p hp]
  let f (x : ℝ) := (|x|+L)^4
  have growth (x : ℝ) : |f x| ≤ (16*(1+L^4))*(1+|x|^4) := by
    rw [abs_of_nonneg (show 0 ≤ f x by dsimp [f]; positivity)]
    by_cases h : L ≤ |x|
    · have e := pow_le_pow_left₀ (add_nonneg (abs_nonneg x) pos) (show |x|+L ≤ 2*|x| by linarith only [h]) 4
      dsimp [f];nlinarith only [e,pow_nonneg pos 4,mul_nonneg (pow_nonneg pos 4) (pow_nonneg (abs_nonneg x) 4)]
    · have e := pow_le_pow_left₀ (add_nonneg (abs_nonneg x) pos) (show |x|+L ≤ 2*L by linarith only [le_of_not_ge h]) 4
      dsimp [f];nlinarith only [e,pow_nonneg (abs_nonneg x) 4,mul_nonneg (pow_nonneg pos 4) (pow_nonneg (abs_nonneg x) 4)]
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  have h := (ThetaResidualMoments.prime_polynomial_growth hAP hF (φ:=f) (by dsimp [f];fun_prop) growth).2
  let Z := ∫ x,f x ∂(haarLaw F:Measure ℝ)
  refine ⟨|Z|+1,by positivity,?_⟩
  filter_upwards [h.eventually_lt_const (show Z < |Z|+1 by linarith only [le_abs_self Z])] with X hX
  apply (prime_mono (f:=fun p => error d p^4) (g:=fun p => f (residual p)) (fun p hp => ?_) X).trans hX.le
  simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) (bound p hp) 4

#print axioms bounded_moment
#print axioms fourth
end Arxiv.«2501.03234».ThetaHardyEndpointFourth
