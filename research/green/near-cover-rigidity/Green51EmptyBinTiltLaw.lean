import Green51TruncatedPoissonLoads
import Green51HistogramHoleInclusion

/-! # The tilted count law for a prescribed uncovered fraction -/

open scoped Pointwise

open Finset Real Filter Green51EmptyBinFrontier Green51NearTilingMenus
namespace Green51NearCoverRigidity
open scoped Topology

noncomputable def atom (t : ℝ) (j : ℕ) :=
  t^j/(j.factorial:ℝ)*hole_weight (penalty t) j/(t*exp t)

theorem atom_pos {t : ℝ} (tp : 0<t) (j : ℕ) : 0<atom t j := by
  have y : 0<penalty t := by rw [penalty_eq tp];positivity [share_pos tp]
  unfold atom hole_weight
  split <;> positivity

theorem atom_zero {t : ℝ} (tp : 0<t) : atom t 0=share t := by
  simp [atom,hole_weight,penalty_eq tp,tp.ne',(exp_pos t).ne',mul_div_cancel_left₀]

theorem atom_positive_index {t : ℝ} (tp : 0<t) (j : ℕ) :
    atom t (j+1)=exp (-t)*t^j/((j+1).factorial:ℝ) := by
  simp only [atom,hole_weight,Nat.succ_ne_zero,if_false,pow_succ,mul_one,exp_neg]
  field_simp

theorem total {t : ℝ} (tp : 0<t) : HasSum (atom t) 1 := by
  have h := ((exponential_series t).add (hasSum_ite_eq (0:ℕ) (penalty t-1))).mul_right ((t*exp t)⁻¹)
  rw [show exp t+(penalty t-1)=t*exp t by unfold penalty;ring,
    mul_inv_cancel₀ (mul_pos tp (exp_pos t)).ne'] at h
  apply h.congr_fun
  intro j
  by_cases z : j=0
  · subst j;simp [atom,hole_weight,div_eq_mul_inv]
  · simp [atom,hole_weight,z,div_eq_mul_inv]

noncomputable def event_mass (t : ℝ) (S : Finset ℕ) := ∑ j∈S,atom t j

theorem event_bounds {t : ℝ} (tp : 0<t) (S : Finset ℕ) :
    0≤event_mass t S ∧ event_mass t S≤1 :=
  ⟨sum_nonneg (fun i _ => (atom_pos tp i).le),sum_le_hasSum _ (fun i _ => (atom_pos tp i).le) (total tp)⟩

theorem prefix_convergence {t : ℝ} (tp : 0<t) :
    Tendsto (fun J => event_mass t (range J)) atTop (𝓝 1) := (total tp).tendsto_sum_nat

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.atom
#print axioms Green51NearCoverRigidity.atom_pos
#print axioms Green51NearCoverRigidity.atom_zero
#print axioms Green51NearCoverRigidity.atom_positive_index
#print axioms Green51NearCoverRigidity.total
#print axioms Green51NearCoverRigidity.event_mass
#print axioms Green51NearCoverRigidity.event_bounds
#print axioms Green51NearCoverRigidity.prefix_convergence
