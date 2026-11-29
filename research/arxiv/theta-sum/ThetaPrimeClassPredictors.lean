import ThetaPrimeLawFibres

/-! Coprime integer periods remain independent after conditioning Haar on any reduced class. -/
namespace Arxiv.«2501.03234».ThetaPrimeClassPredictors
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPeriodMeans ThetaConditionalRows
open ThetaHaarUnitLevel ThetaIdentityFiber ThetaConditionalHaar ThetaNaturalPrimeMeans ThetaPrimeLawFibres
noncomputable section
local instance (n : ℕ) : NeZero n.factorial := ⟨Nat.factorial_ne_zero _⟩

theorem coprime {m q : ℕ} [NeZero m] [NeZero q] (hc : m.Coprime q)
    {g b : ℕ → ℝ} (hg : OnMod m g) (hb : OnMod q b) :
    (∫ x,cylinder m g x*cylinder q b x ∂haar)=(∫ x,cylinder m g x ∂haar)*(∫ x,cylinder q b x ∂haar) := by
  let U := max (m*q) (max m q)
  have l : m ≤ U := (le_max_left m q).trans (le_max_right _ _)
  have r : q ≤ U := (le_max_right m q).trans (le_max_right _ _)
  have hg' := onMod_lift (Nat.dvd_factorial (NeZero.pos m) le_rfl) hg
  have hb' := onMod_lift (Nat.dvd_factorial (NeZero.pos q) le_rfl) hb
  have hprod : OnMod (m*q) (fun n => g n*b n) := fun n =>
    congrArg₂ (·*·) (onMod_lift (Nat.dvd_mul_right m q) hg n) (onMod_lift (Nat.dvd_mul_left q m) hb n)
  have eq (x : G) : cylinder m g x*cylinder q b x=cylinder U (fun n => g n*b n) x := by
    rw [cylinder_lift l hg',cylinder_lift r hb'];rfl
  simp_rw [eq];rw [integral_cylinder,integral_cylinder,integral_cylinder,
    unitMean_lift (Nat.dvd_factorial (Nat.mul_pos (NeZero.pos m) (NeZero.pos q)) (le_max_left _ _)) hprod,
    unitMean_lift (Nat.dvd_factorial (NeZero.pos m) le_rfl) hg,unitMean_lift (Nat.dvd_factorial (NeZero.pos q) le_rfl) hb,unitMean_mul hc hg hb]

theorem flat (hAP : ProgressionMangoldt) {m q : ℕ} [NeZero m] [NeZero q] (hc : m.Coprime q)
    {g : ℕ → ℝ} (hg : OnMod m g) (φ : ℝ → ℝ) (u : (ZMod q)ˣ) :
    localMean q (fun x => φ (cylinder m g x)) u=∫ x,φ (cylinder m g x) ∂haar := by
  let v := fun n => φ (g n)
  let b := selectClass (u:ZMod q).val q
  have e (x : G) : (cell q u).indicator (cylinder m v) x=cylinder m v x*cylinder q b x := by
    rw [←ThetaConditionalHaar.indicator_one]
    by_cases h : x∈cell q u
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show x∈fibre q (u:ZMod q).val from h)];simp
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show x∉fibre q (u:ZMod q).val from h)];simp
  have w : (∫ x,cylinder q b x ∂haar)=haar.real (cell q u) := by
    simp_rw [show ∀ x,cylinder q b x=(cell q u).indicator (fun _ => (1:ℝ)) x from fun x => (ThetaConditionalHaar.indicator_one ..).symm]
    exact integral_indicator_one (ThetaConditionalHaar.measurable q _)
  change (q.totient:ℝ)*(∫ x in cell q u,cylinder m v x ∂haar)=∫ x,cylinder m v x ∂haar
  rw [←integral_indicator (show MeasurableSet (cell q u) from ThetaConditionalHaar.measurable q _)]
  simp_rw [e];rw [coprime hc (fun n => congrArg φ (hg n)) (selectClass_mod _ q),w,ThetaPrimeLawFibres.mass q hAP u]
  field_simp [Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne']

#print axioms coprime
#print axioms flat
end
end Arxiv.«2501.03234».ThetaPrimeClassPredictors
