import ThetaQuadraticLawDistance
import ThetaClassProxyLaw
import ThetaNonlinearClassVariance

/-! Quantitative Lévy–Prokhorov convergence of every prime-modulus conditional law. -/
namespace Arxiv.«2501.03234».ThetaPrimeClassLawDistance
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPeriodMeans ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeLaw ThetaPrimeLawFibres ThetaClassProxyLaw ThetaPrimeAmplitudeLimit
open ThetaDisjointPrimeCofactors ThetaPrimeDivisibleMass ThetaPrimeFreeConductorLimit ThetaHaarOptimalPeriodError
noncomputable section

def root (x : ℝ) := x^((3:ℝ)⁻¹)

theorem root_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg hx _
theorem cube {x : ℝ} (hx : 0 ≤ x) : (root x)^3=x := Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ)≠0)
theorem continuous_root : Continuous root := by unfold root;fun_prop (disch := norm_num)

def bound (q : ℕ) := root ((q.totient:ℝ)*multipleMass q)+root (multipleMass q)

theorem period_cost (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {m q : ℕ} [NeZero q] [NeZero m] (hc : m.Coprime q) (u : (ZMod q)ˣ) :
    levyProkhorovDist ((source q u).map (fun x => F x)) (haarLaw F : Measure ℝ) ≤
      root ((q.totient:ℝ)*missing m)+root (missing m) := by
  let P := source q u
  let inst : IsProbabilityMeasure P := prob q hAP u
  obtain ⟨g,hg,I,B⟩ := period hAP hF m (NeZero.pos m)
  let C := cylinder m g
  let mf := (Lp.stronglyMeasurable F).measurable
  let mc := (continuous_cylinder m g).measurable
  have hn : 0 ≤ missing m := tsum_nonneg (lost_nonneg m)
  have ht : 0 ≤ (q.totient:ℝ)*missing m := mul_nonneg (Nat.cast_nonneg _) hn
  have L := ThetaQuadraticLawDistance.close (P:=P) mf mc (ThetaClassProxyLaw.integrable q hAP u I)
    (root_nonneg ht) (by rw [cube ht];exact (ThetaClassProxyLaw.cost q hAP u I (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left B (Nat.cast_nonneg _)))
  have G := ThetaQuadraticLawDistance.close mf mc I (root_nonneg hn) ((cube hn).symm ▸ B)
  change levyProkhorovDist (P.map (fun x => F x)) (haar.map (fun x => F x)) ≤ _
  apply (levyProkhorovDist_triangle _ (P.map C) _).trans
  apply add_le_add L
  rw [show P.map C=haar.map C from identical q hAP hc hg u,levyProkhorovDist_comm];exact G

theorem original (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {q : ℕ} [NeZero q] (hq : q.Prime) (u : (ZMod q)ˣ) :
    levyProkhorovDist (ThetaShortConditionalLaw.law F
      (ThetaShortConditionalLaw.positive hAP (NeZero.pos q) (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u)) : Measure ℝ)
      (haarLaw F : Measure ℝ) ≤ bound q := by
  have H := ThetaPrimeFreeConductorLimit.limit hq
  have L := (continuous_root.continuousAt.tendsto.comp (H.const_mul (q.totient:ℝ))).add (continuous_root.continuousAt.tendsto.comp H)
  apply ge_of_tendsto L
  apply Eventually.of_forall;intro n
  let m := level q n
  let inst : NeZero m := ⟨(ThetaPrimeFreeConductorLimit.positive q n).ne'⟩
  exact period_cost hAP hF ((hq.coprime_iff_not_dvd.mpr (free hq n)).symm) u

#print axioms period_cost
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeClassLawDistance
