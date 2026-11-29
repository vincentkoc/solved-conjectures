import Erdos478LogarithmicPredictionRate
import Erdos478UniformProfileWindows

/-! # One ordinary-prime cutoff works for every factorial-gap forecast -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real SplittingDensity GapDensity GapSieve BandWeights BinaryGap
open scoped Classical
noncomputable section

def primeErrors (s : Finset ℕ) (P : Forecast) (p : ℕ) :=
  errors s P (fun k => (endpoints k p).card)

private abbrev Profiles (J : ℕ) := (i : Icc 2 J) → Fin (i.val+1)

private def forecastTest (J : ℕ) (s : Finset ℕ) (t : ℕ) (P : Forecast) (u : Profiles J) : Bool :=
  decide (errors s P (extend (Icc 2 J) (fun i => (u i).val))≤t)

private theorem same_fraction {s : Finset ℕ} {J t : ℕ} {P Q : Forecast} (inside : ∀ l∈s, 2≤l ∧ l≤J)
    (eq : forecastTest J s t P=forecastTest J s t Q) (X : ℕ) :
    fraction X (fun p => primeErrors s P p≤t)=fraction X (fun p => primeErrors s Q p≤t) := by
  have same (p : ℕ) (hp : p.Prime) : primeErrors s P p≤t ↔ primeErrors s Q p≤t := by
    let x (k : ℕ) := (endpoints k p).card
    let u : Profiles J := fun i => ⟨x i.val,Nat.lt_succ_of_le (LocalWitness.all_prime_endpoint_bound
      (mem_Icc.mp i.prop).1 hp)⟩
    have e := congrFun eq u
    change decide (errors s P (extend (Icc 2 J) (fun i => x i.val))≤t)=
      decide (errors s Q (extend (Icc 2 J) (fun i => x i.val))≤t) at e
    rw [errors_extend P x inside,errors_extend Q x inside] at e
    exact decide_eq_decide.mp e
  apply congrArg (fun u : Finset ℕ => (u.card:ℝ)/(Nat.primesLE X).card)
  ext p
  simp only [mem_filter]
  exact and_congr_right fun hp => same p (Nat.mem_primesLE.mp hp).2

/-- At fixed length cutoff only finitely many empirical events can be induced,
even when the forecast can be an arbitrary function of exact earlier counts. -/
theorem common_cutoff {s : Finset ℕ} {J t : ℕ} (inside : ∀ l∈s, 2≤l ∧ l≤J) {R : ℝ}
    (each : ∀ P : Forecast, ∀ᶠ X : ℕ in atTop, fraction X (fun p => primeErrors s P p≤t)<R) :
    ∀ᶠ X : ℕ in atTop, ∀ P : Forecast, fraction X (fun p => primeErrors s P p≤t)<R := by
  let tags := Set.range (forecastTest J s t)
  let rep (u : tags) := u.prop.choose
  have all : ∀ᶠ X : ℕ in atTop, ∀ u : tags, fraction X (fun p => primeErrors s (rep u) p≤t)<R :=
    eventually_all.mpr (fun u => each (rep u))
  filter_upwards [all] with X bound
  intro P
  let u : tags := ⟨forecastTest J s t P,⟨P,rfl⟩⟩
  have eq : forecastTest J s t (rep u)=forecastTest J s t P := u.prop.choose_spec
  exact (same_fraction inside eq X).symm.trans_lt (bound u)

/-- The error lower-tail estimate is uniform at both cutoffs. In particular
the rule can be selected anew after the two cutoffs have been chosen. -/
theorem uniform_prediction (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {b z A : ℝ} (hb : 0≤b) (hz : 0<z) (hz' : z≤1) (hA : A<(1-z)/3+b*log z) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ P : Forecast,
      fraction X (fun p => primeErrors (eligible J) P p≤⌊b*log (log J)⌋₊)<exp (-A*log (log J)) := by
  filter_upwards [logarithmic_rate input hb hz hz' hA] with J h
  have inside (l) (hl : l∈eligible J) := And.intro (eligible_mem.mp hl).1.two_le (eligible_mem.mp hl).2.2.2
  apply common_cutoff inside
  intro P
  exact (forecast_limit pit P _ inside).eventually_lt_const (h P)

#print axioms common_cutoff
#print axioms uniform_prediction
end
end Erdos478.CollisionPatterns
