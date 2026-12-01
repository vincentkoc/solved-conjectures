import Green51TwoRowCalibration
import Green51SparseAdaptiveRepairWindow

/-! # One-row correction above the tuned surviving load -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51RandomCubicWindow Green51AdaptiveShearRepair Green51BalancedOmissions
open Green51SparseCoverTime
open scoped Classical

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem scaled_exponential {ε v μ : ℝ} (pos : 0<ε) (agree : v= -Real.log ε)
    (cap : μ≤(7/8)*v) : ε*Real.exp μ≤Real.exp (-v/8) := by
  calc ε*Real.exp μ = Real.exp (Real.log ε+μ) := by rw [Real.exp_add,Real.exp_log pos]
       _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem tuned_failure_bound {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (z : (Fin n → Kˣ×K) → Fin n → K) :
    let v := -Real.log (orbitError K (2^(e+m)-3))
    loadAt K m e n≤(7/8)*v → event_mean (fun u => ¬shatters m e (z u) u) ≤
      (n:ℝ)/Fintype.card K+2*Real.exp (-v/8) := by
  let d := 2^(e+m)-3
  let ε := orbitError K d
  let h : ℝ := (orbit K d).card
  let q : ℝ := Fintype.card K
  let t := q*rate n
  let μ := h*t
  let v := -Real.log ε
  change loadAt K m e n≤(7/8)*v → _
  intro cap
  have mu : loadAt K m e n=μ := by unfold loadAt μ h t q d;ring
  have data := orbit_error_size (K:=K) d
  have root := scaled_exponential (ε:=ε) (μ:=μ) data.1 (show v= -Real.log ε from rfl) (mu ▸ cap)
  have t0 : 0≤t := by unfold t q rate;positivity
  have st : t≤ε*μ := by
    have bd := mul_le_mul_of_nonneg_right data.2 t0
    change 1*t≤h*ε*t at bd
    calc t ≤ h*ε*t := by simpa only [one_mul] using bd
         _ = ε*μ := by unfold μ;ring
  have exp := mul_le_mul_of_nonneg_left (show μ≤Real.exp μ by linarith [Real.add_one_le_exp μ]) data.1.le
  have orig := shattering_failure hm dim e z
  change _≤(n:ℝ)/q+t+ε*Real.exp μ at orig
  exact orig.trans (by change _≤(n:ℝ)/q+2*Real.exp (-v/8);linarith [st.trans (exp.trans root)])

end Green51RepairCapacity

#print axioms Green51RepairCapacity.scaled_exponential
#print axioms Green51RepairCapacity.tuned_failure_bound
