import ThetaHaarWeightedTransfer

/-! Coprime periodic cylinders on profinite units are exactly independent. -/
namespace Arxiv.«2501.03234».ThetaCoprimeHaarTests
open Filter Topology MeasureTheory ThetaProfiniteUnits ThetaConditionalRows ThetaPeriodMeans
noncomputable section

theorem product {T p : ℕ} [NeZero p] (hc : T.factorial.Coprime p)
    {a b : ℕ → ℝ} (ha : OnMod T.factorial a) (hb : OnMod p b) :
    (∫ x,cylinder T a x*cylinder p b x ∂haar)=(∫ x,cylinder T a x ∂haar)*(∫ x,cylinder p b x ∂haar) := by
  let U := max (T.factorial*p) (max T p)
  have l : T ≤ U := (le_max_left T p).trans (le_max_right _ _)
  have r : p ≤ U := (le_max_right T p).trans (le_max_right _ _)
  letI (n : ℕ) : NeZero n.factorial := ⟨Nat.factorial_ne_zero _⟩
  have hb' := onMod_lift (Nat.dvd_factorial (NeZero.pos p) le_rfl) hb
  have hprod : OnMod (T.factorial*p) (fun n => a n*b n) := fun n =>
    congrArg₂ (·*·) (onMod_lift (Nat.dvd_mul_right T.factorial p) ha n) (onMod_lift (Nat.dvd_mul_left p T.factorial) hb n)
  have eq (x : G) : cylinder T a x*cylinder p b x=cylinder U (fun n => a n*b n) x := by
    rw [cylinder_lift l ha,cylinder_lift r hb'];rfl
  simp_rw [eq];rw [integral_cylinder,integral_cylinder,integral_cylinder,
    unitMean_lift (Nat.dvd_factorial (Nat.mul_pos (Nat.factorial_pos _) (NeZero.pos p)) (le_max_left _ _)) hprod,
    unitMean_lift (Nat.dvd_factorial (NeZero.pos p) le_rfl) hb,unitMean_mul hc ha hb]

#print axioms product
end
end Arxiv.«2501.03234».ThetaCoprimeHaarTests
