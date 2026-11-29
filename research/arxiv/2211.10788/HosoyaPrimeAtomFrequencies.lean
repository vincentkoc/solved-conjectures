import HosoyaPrimeGcdProbability

/-! Relative prime frequencies for a union of reduced classes and
for one atom of the shifted gcd law. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset Filter Topology ShiftedGcdLaw CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def inClasses (x M : ℕ) (S : Finset ℕ) := x.primesLE.filter fun p => p%M∈S

def exactSeeds (x c r d k : ℕ) := x.primesLE.filter fun p => value c r d p=k

theorem residue_frequency (bv : BombieriVinogradov) {M : ℕ} (mp : 0<M) (S : Finset ℕ)
    (sub : S⊆reduced M) :
    Tendsto (fun x => ((inClasses x M S).card:ℝ)/x.primeCounting) atTop (𝓝 (S.card/(M.totient:ℝ))) := by
  let f := fun n : ℕ => if n∈S then 1 else 0
  have mdl : residueLaw M f 1=(S.card:ℝ)/M.totient := by
    simp only [residueLaw,histogram_val,reduced_card]
    have eq : ((reduced M).filter fun n => f n=1)=S := by
      ext n
      by_cases h : n∈S
      · simp [f,h,sub h]
      · simp [f,h]
    rw [eq]
  have obs (x : ℕ) : empirical x (fun p => f (p%M)) 1=((inClasses x M S).card:ℝ)/x.primeCounting := by
    simp [empirical,histogram_val,inClasses,f,Nat.primesLE_card_eq_primeCounting]
  have lim := (fixed_discrepancy bv mp).const_mul (2*(M.totient:ℝ))
  rw [mul_zero] at lim
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [lim.eventually_lt_const ep,eventually_ge_atTop 2] with x small big
  have xp : x.primeCounting≠0 := fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega
  have h := histogram_residue_bound x M mp xp f
  have coord := (lp.norm_apply_le_norm (p:=1) (by norm_num)
    (empirical x (fun p => f (p%M))-residueLaw M f) 1).trans h
  change ‖empirical x (fun p => f (p%M)) 1-residueLaw M f 1‖≤_ at coord
  rw [obs,mdl] at coord
  rw [dist_eq_norm]
  exact coord.trans_lt (by simpa only [←mul_div_assoc] using small)

theorem atom_frequency (bv : BombieriVinogradov) (c r d k : ℕ) (dp : 0<d) :
    Tendsto (fun x => ((exactSeeds x c r d k).card:ℝ)/x.primeCounting) atTop (𝓝 (law c r d k)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [total_variation_limit bv c d dp ep,eventually_ge_atTop (r*r)] with x sm large
  have h := (lp.norm_apply_le_norm (p:=1) (by norm_num) (empirical x (value c r d)-law c r d) k).trans_lt
    (sm r (Nat.le_sqrt.mpr large))
  change ‖empirical x (value c r d) k-law c r d k‖<ε at h
  simpa only [empirical,histogram_val,Nat.primesLE_card_eq_primeCounting,exactSeeds,dist_eq_norm] using h

#print axioms residue_frequency
#print axioms atom_frequency
end
end Arxiv.«2211.10788».PrimeGcdAtoms
