import HosoyaJointRootCounts
import HosoyaDicksonPrimeSupport
import LucasFibonacciExcludedPrimes

/-! Ordinary counts for the two Hosoya prime-divisor exclusions. -/
namespace Arxiv.«2211.10788».JointExclusion
open Finset Filter Topology Erdos478.RootMoments

theorem quadratic_residues {p : ℕ} (hp : p.Prime) :
    quadraticObstruction p ↔ p%44 ∈ ({13,17,21,29,41}:Finset ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rcases hp.eq_two_or_odd with rfl|odd
  · unfold quadraticObstruction; decide
  have four : p%4≠3 ↔ p%4=1 := by omega
  have recip (h : p%4=1) : IsSquare (11:ZMod p) ↔ IsSquare (p:ZMod 11) := by
    simpa only [Nat.cast_ofNat] using ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h (by decide : 11≠2)
  have char : quadraticObstruction p ↔ p%4=1 ∧ ¬IsSquare (p:ZMod 11) := by
    rw [quadraticObstruction,ZMod.exists_sq_eq_neg_one_iff,four]
    exact and_congr_right (fun h => not_congr (recip h))
  have values : ∀ r : Fin 44,
      (r.val%4=1 ∧ ¬IsSquare (r.val:ZMod 11)) ↔ r.val∈({13,17,21,29,41}:Finset ℕ) := by decide
  have eq : (p:ZMod 11)=((p%44:ℕ):ZMod 11) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq p 44).symm.of_dvd (by decide))
  rw [char,eq]
  simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 44)] using values ⟨p%44,Nat.mod_lt _ (by decide)⟩

def unionObstruction (p : ℕ) : Prop := DicksonDivisors.cubicObstruction p ∨ quadraticObstruction p

theorem union_excludes {p : ℕ} (hp : p.Prime) (test : unionObstruction p) :
    CubicDensity.missesBoth p := by
  rcases test with hc|hq
  · exact DicksonDivisors.cubic_excludes hc
  · let : Fact p.Prime := ⟨hp⟩
    have upper := not_dvd_lucasFibonacciSum_of_mod_44 hp ((quadratic_residues hp).mp hq)
    intro n
    refine ⟨upper n,fun hit => ?_⟩
    obtain ⟨m,hm⟩ := (DicksonDivisors.same_prime_support p).mpr ⟨n,hit⟩
    exact upper m hm

/-- Ordinary joint law from the degree-one prime ideal theorem. -/
theorem ordinary_law_of_pit (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem) (v : Bool → Bool → ℝ) :
    Tendsto (fun X : ℕ => (∑ p ∈ X.primesLE, primeStatistic v p)/X.primeCounting)
      atTop (𝓝 (table v)) := by
  apply (joint_mean (Erdos478.GapDensity.countingAverage pit) v).congr
  intro X
  change (X.primeCounting:ℝ)⁻¹ * (∑ p ∈ X.primesLE, primeStatistic v p) = _
  rw [div_eq_inv_mul]

open scoped Classical in
private theorem indicator_density (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem)
    (v : Bool → Bool → ℝ) (P : ℕ → Prop) (h : ∀ p, primeStatistic v p = if P p then 1 else 0) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter P).card:ℝ)/X.primeCounting) atTop (𝓝 (table v)) := by
  apply (ordinary_law_of_pit pit v).congr
  intro X
  simp_rw [h]
  rw [←sum_filter]
  simp

open scoped Classical in
/-- Exactly one third of primes pass at least one of the two divisor exclusions. -/
theorem union_of_pit (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter unionObstruction).card:ℝ)/X.primeCounting) atTop (𝓝 (1/3)) := by
  let v : Bool → Bool → ℝ := fun c q => if c || q then 1 else 0
  have h := indicator_density pit v unionObstruction (by
    intro p
    by_cases hc : DicksonDivisors.cubicObstruction p <;> by_cases hq : quadraticObstruction p <;>
      simp [primeStatistic,v,unionObstruction,hc,hq])
  rwa [show table v = 1/3 by norm_num [table,v]] at h

open scoped Classical in
/-- The overlap of the two tests has ordinary relative prime density one thirty-sixth. -/
theorem intersection_of_pit (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter (fun p => DicksonDivisors.cubicObstruction p ∧ quadraticObstruction p)).card:ℝ) /
      X.primeCounting) atTop (𝓝 (1/36)) := by
  let v : Bool → Bool → ℝ := fun c q => if c && q then 1 else 0
  have h := indicator_density pit v (fun p => DicksonDivisors.cubicObstruction p ∧ quadraticObstruction p) (by
    intro p
    by_cases hc : DicksonDivisors.cubicObstruction p <;> by_cases hq : quadraticObstruction p <;>
      simp [primeStatistic,v,hc,hq])
  rw [show table v = 1/36 by norm_num [table,v]] at h
  convert h using 1
  congr!

open scoped Classical in
theorem missing_lower_of_pit (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem)
    {c : ℝ} (hc : c < 1/3) :
    ∀ᶠ X : ℕ in atTop, c < ((X.primesLE.filter CubicDensity.missesBoth).card:ℝ)/X.primeCounting := by
  filter_upwards [(union_of_pit pit).eventually_const_lt hc] with X h
  apply h.trans_le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun p hp h => union_excludes (Nat.prime_of_mem_primesLE hp) h))

#print axioms quadratic_residues
#print axioms union_excludes
#print axioms ordinary_law_of_pit
#print axioms union_of_pit
#print axioms intersection_of_pit
#print axioms missing_lower_of_pit

end Arxiv.«2211.10788».JointExclusion
