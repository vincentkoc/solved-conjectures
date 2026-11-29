import HosoyaPrimeGcdProbability
import HosoyaGcdEventMass

/-! Every divisibility probability under the limiting law is an explicit
rational number counted in a single finite period. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Topology CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def divisibleResidues (m c r d : ℕ) := (reduced (period m)).filter (fun a => m∣value c r d a)

theorem divisibility_probability (bv : BombieriVinogradov) (c r d m : ℕ) (dp : 0<d) (mp : 0 < m) :
    eventMass {k | m∣k} (law c r d)=((divisibleResidues m c r d).card:ℝ)/(period m).totient := by
  let S : Set ℕ := {k | m∣k}
  have full : Tendsto (fun x => empirical x (value c r d)) atTop (𝓝 (law c r d)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [total_variation_limit bv c d dp ep,eventually_ge_atTop (r*r)] with x h rh
    simpa only [dist_eq_norm] using h r (Nat.le_sqrt.mpr rh)
  have finite : Tendsto (fun x => empirical x (clipped m c r d)) atTop
      (𝓝 (residueLaw (period m) (clipped m c r d))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [finite_residue_approximation bv m mp ep] with x h
    simpa only [dist_eq_norm] using h c r d
  have same (x : ℕ) : eventMass S (empirical x (value c r d))=
      eventMass S (empirical x (clipped m c r d)) := by
    simp [empirical,event_histogram,S,clipped,Nat.dvd_gcd_iff]
  have l := (eventMass S).continuous.continuousAt.tendsto.comp full
  have f := (eventMass S).continuous.continuousAt.tendsto.comp finite
  have eq : eventMass S (law c r d)=eventMass S (residueLaw (period m) (clipped m c r d)) :=
    tendsto_nhds_unique (l.congr same) f
  rw [←show S={k | m∣k} from rfl,eq]
  simp [residueLaw,event_histogram,S,clipped,Nat.dvd_gcd_iff,divisibleResidues,reduced_card]

#print axioms divisibility_probability
end
end Arxiv.«2211.10788».ShiftedGcdLaw
