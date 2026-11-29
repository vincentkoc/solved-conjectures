import ThetaDisjointPrimeCofactors
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Factorization.Basic

/-! Exhausting the conductor spectrum away from a fixed prime. -/
namespace Arxiv.«2501.03234».ThetaPrimeFreeConductorLimit
open Nat Finset Filter Topology Real ThetaDisjointPrimeCofactors ThetaAllConductorEnergy
open ThetaPrimeDivisibleMass ThetaConductorTailMeanTransfer
noncomputable section

def level (p N : ℕ) := ordCompl[p] N.factorial

theorem free {p : ℕ} (hp : p.Prime) (N : ℕ) : ¬p∣level p N :=
  Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero _)

theorem positive (p N : ℕ) : 0 < level p N := Nat.div_pos (Nat.ordProj_le _ (Nat.factorial_ne_zero _)) (Nat.ordProj_pos ..)

theorem capture {p q N : ℕ} (hp : p.Prime) (hd : ¬p∣q) (h : q ≤ N) : q∣level p N := by
  have hq : 0 < q := Nat.pos_of_ne_zero (fun e => hd (e ▸ dvd_zero _))
  have c := (hp.coprime_iff_not_dvd.mpr hd).symm.pow_right (N.factorial.factorization p)
  have H := Nat.dvd_factorial hq h
  rw [←Nat.ordProj_mul_ordCompl_eq_self N.factorial p] at H
  exact c.dvd_of_dvd_mul_left H

theorem limit {p : ℕ} (hp : p.Prime) :
    Tendsto (fun N => missing (level p N)) atTop (𝓝 (multipleMass p)) := by
  let f := fun q : ℕ => if p∣q then energy q else 0
  have h (q : ℕ) : Tendsto (fun N => lost (level p N) q) atTop (𝓝 (f q)) := by
    apply tendsto_const_nhds.congr'
    by_cases d : p∣q
    · exact Eventually.of_forall (fun N => by simp [f,lost,d,show ¬q∣level p N from fun z => free hp N (d.trans z)])
    · filter_upwards [eventually_ge_atTop q] with N hN;simp [f,lost,d,capture hp d hN]
  have bound (N q : ℕ) : ‖lost (level p N) q‖ ≤ energy q := by
    rw [Real.norm_eq_abs,abs_of_nonneg (lost_nonneg ..)]
    unfold lost;split <;> simp [energy_nonneg]
  have T := tendsto_tsum_of_dominated_convergence ThetaConductorModelMean.tail.1 h (Eventually.of_forall bound)
  have inj : Function.Injective (fun n : ℕ => n*p) := fun _ _ z => Nat.eq_of_mul_eq_mul_right hp.pos z
  have V : ∀ q, q∉Set.range (fun n : ℕ => n*p) → f q=0 := by
    intro q hq;exact if_neg (fun ⟨k,hk⟩ => hq ⟨k,(Nat.mul_comm ..).trans hk.symm⟩)
  have H := (inj.hasSum_iff V).mp (show HasSum (fun n : ℕ => f (n*p)) (multipleMass p) from by
    simpa only [multipleMass,f,dvd_mul_left,if_true] using (finite_mass hp.pos).hasSum)
  simpa only [missing,H.tsum_eq] using T

#print axioms capture
#print axioms limit
end
end Arxiv.«2501.03234».ThetaPrimeFreeConductorLimit
