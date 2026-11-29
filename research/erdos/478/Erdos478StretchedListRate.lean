import Erdos478StretchedListErrors

/-! # A logarithmic success rate for stretched-exponential adaptive lists -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap BandWeights GapSieve GapDensity SplittingDensity FirstCollision
open scoped Classical
noncomputable section

/-- One empirical cutoff per J handles every list of at most exp((log J)^η)
forecasts. The bound holds for every exponent strictly below (1−η)/3. -/
theorem stretched_list_bound (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {η A : ℝ} (hp : 0<η) (h1 : η<1) (hA : A<(1-η)/3) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ (L : ℕ) (P : Fin L → Forecast),
      (L:ℝ)≤exp ((log J)^η) → fraction X (covered P (eligible J))<exp (-A*log (log J)) := by
  obtain ⟨B,ab,bh⟩ := exists_between hA
  have grow := tendsto_exp_atTop.comp (loglog_grows.const_mul_atTop (sub_pos.mpr ab))
  filter_upwards [stretch_euler_rate input hp h1 bh,stretch_fee (B:=B) hp,
    (stretch_cut_growth hp).eventually_gt_atTop 0,grow.eventually_gt_atTop 3] with J prod fee pos margin
  let H := stretchCut η J
  let v := exp (-B*log (log J))
  filter_upwards [list_frequency pit (J:=J) pos (show 0<v from exp_pos _)] with X bound
  intro L P size
  have here := bound L P (forecastBand H J) (fun l hl => by
    obtain ⟨p,q,s,u,t⟩ := forecastBand_mem.mp hl
    exact ⟨p,q,s,u.le,t⟩)
  change fraction X _<forecastProduct H J+_+v at here
  have m : 3<exp ((B-A)*log (log J)) := margin
  have narrow := mul_lt_mul_of_pos_right m (exp_pos (-B*log (log J)))
  rw [← exp_add,show (B-A)*log (log J)+ -B*log (log J)= -A*log (log J) by ring] at narrow
  have model : forecastProduct H J≤v := prod
  have lost : ((L-1:ℕ):ℝ)/(H:ℝ)≤v := fee L size
  apply (prime_fraction_mono X (fun p _ => band_covered P J H p)).trans_lt
  dsimp [v] at *
  linarith only [here,model,lost,narrow]

#print axioms stretched_list_bound
end
end Erdos478.CollisionPatterns
