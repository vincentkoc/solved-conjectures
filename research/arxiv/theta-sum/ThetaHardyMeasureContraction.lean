import ThetaHardyOrbitEscape

/-! A scale-uniform recurrence for the Haar concentration of the full signed Hardy mark. -/
noncomputable section
open MeasureTheory Filter Topology Finset Set
namespace Arxiv.«2501.03234».ThetaHardyMeasureContraction
open ThetaHardyPrimeOrbitMean ThetaHardyOrbitEscape ThetaProfiniteUnits ThetaHardyTranslatedRows
open ThetaHardyFlipConcentration ThetaHardyFlipTerms ThetaHardyOrbitDisplacement

lemma averaged_integrable {p : ℕ} (hp : p.Prime) {f : G → ℝ} (hf : Integrable f haar) :
    Integrable (fun x => mean hp (fun v => f (shift hp v*x))) haar := by
  let : Fact p.Prime := ⟨hp⟩
  exact (integrable_finsetSum univ (f:=fun v x => f (shift hp v*x)) (fun v _ =>
    (measurePreserving_mul_left haar (shift hp v)).integrable_comp_of_integrable hf)).div_const _

lemma invariant {p : ℕ} (hp : p.Prime) {f : G → ℝ} (hf : Integrable f haar) :
    (∫ x,mean hp (fun v => f (shift hp v*x)) ∂haar)=∫ x,f x ∂haar := by
  let : Fact p.Prime := ⟨hp⟩
  unfold mean
  rw [integral_div,integral_finsetSum (f:=fun v x => f (shift hp v*x)) _ (fun v _ =>
    (measurePreserving_mul_left haar (shift hp v)).integrable_comp_of_integrable hf)]
  simp_rw [integral_mul_left_eq_self]
  exact mean_const hp _

theorem eventual {d : ℝ} (hd : 0<d) :
    ∃ P : ℕ,∀ p≥P,∀ hp : p.Prime,∀ t r R : ℝ, r ≤ scale p d/4 → r+budget d*scale p d ≤ R →
      mass d t r ≤ fraction d*mass d t R := by
  obtain ⟨N,h⟩ := ThetaHardyUniformCorrelation.positive hd
  refine ⟨max N 3,?_⟩
  intro p hN hp t r R hr hR
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
  have intg (s : ℝ) : Integrable (markEvent d t s) haar := (integrable_const _).indicator (meas hd t s)
  have eq (s : ℝ) : (∫ x,markEvent d t s x ∂haar)=mass d t s := integral_indicator_one (meas hd t s)
  have H := integral_mono (averaged_integrable hp (intg r)) ((intg R).const_mul (fraction d))
    (pointwise hp ho hd t r R hr hR (h p (by omega) hp))
  rwa [invariant hp (intg r),integral_const_mul,eq,eq] at H

#print axioms eventual
end Arxiv.«2501.03234».ThetaHardyMeasureContraction
