import Erdos478PolynomialForecastBounds
import Erdos478ForecastCorrectionBudget
import Erdos478ForecastCorrectionWords

/-! # Fixed error allowances and boundary exponents for polynomial forecast lists -/

namespace Erdos478.CollisionPatterns
open Finset Filter Real Topology FirstCollision BinaryGap BandWeights GapDensity GapSieve SplittingDensity
open scoped Classical
noncomputable section

theorem tolerant_polynomial_menu (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {α β R : ℝ} (hp : 0<β) (h1 : β<1) (m M : ℕ) (gap : α+(M:ℝ)<β*(m:ℝ)) (margin : poissonBelow β m<R) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ (L : ℕ) (P : Fin L → Forecast),
      (L:ℝ)≤(J:ℝ)^α → fraction X (withinErrors M P (eligible J))<R := by
  obtain ⟨τ,lower,upper⟩ := exists_between gap
  filter_upwards [correction_budget M lower,polynomial_menu_bound pit input hp h1 m upper margin] with J budget cap
  filter_upwards [cap] with X atX
  intro L P size
  let N := L*((J+1)^M)
  let e : (Fin L × Correction J M) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N,Correction])
  let Q (z : Fin N) := corrected (P (e.symm z).1) (e.symm z).2
  apply lt_of_le_of_lt _ (atX N Q (budget L size))
  apply prime_fraction_mono
  intro p _ near
  have yes := correction_cover P (s:=eligible J) (J:=J) (fun l hl =>
    ⟨(eligible_mem.mp hl).1.pos,(eligible_mem.mp hl).2.2.2⟩) p near
  obtain ⟨z,hz⟩ := yes
  exact ⟨e z,by simpa only [Q,e.symm_apply_apply] using hz⟩

theorem poisson_continuous {β : ℝ} (hp : 0<β) (m : ℕ) : ContinuousAt (fun z => poissonBelow z m) β := by
  unfold poissonBelow poissonLevel intensity
  fun_prop (disch := positivity)

/-- A limiting band boundary allows equality in the exponent cost. -/
theorem boundary_polynomial_menu (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {α β R : ℝ} (hp : 0<β) (h1 : β<1) (m M : ℕ) (hm : 0 < m)
    (gap : α+(M:ℝ)≤β*(m:ℝ)) (margin : poissonBelow β m<R) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ (L : ℕ) (P : Fin L → Forecast),
      (L:ℝ)≤(J:ℝ)^α → fraction X (withinErrors M P (eligible J))<R := by
  have near := (poisson_continuous hp m).tendsto.eventually_lt_const margin
  have greater : ∀ᶠ z in 𝓝[>] β, β<z := self_mem_nhdsWithin
  have under : ∀ᶠ z in 𝓝 β, z<1 := Iio_mem_nhds h1
  obtain ⟨z,lo,hi,fit⟩ := (greater.and ((under.and near).filter_mono nhdsWithin_le_nhds)).exists
  exact tolerant_polynomial_menu pit input (hp.trans lo) hi m M
    (gap.trans_lt (mul_lt_mul_of_pos_right lo (by exact_mod_cast hm))) fit

#print axioms tolerant_polynomial_menu
#print axioms boundary_polynomial_menu
end
end Erdos478.CollisionPatterns
