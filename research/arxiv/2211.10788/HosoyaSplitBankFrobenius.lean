import HosoyaSplitBankFactorization
import HosoyaSplitOrderConvergence

/-! Unconditional finite-test densities in the remaining split residue class. -/
namespace Arxiv.«2211.10788».SplitPrimeIndex
open Polynomial Finset Filter Topology OddHosoyaAction OddHosoyaAction.QuadraticCRT PrimeIndexStrata
open DicksonModels Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

theorem bank_mean (A : PrimeAverage) (s : Finset Nat.Primes) (r : ℕ) (odds : ∀ i∈s,Odd i.val)
    (h5 : five∈s) (h11 : eleven∈s) :
    Tendsto (fun X => A.avg X (fun p => if splitGate p ∧ allTests s r p then (1:ℝ) else 0))
      atTop (𝓝 (finiteValue s r)) := by
  let dv := divides_220 s r h5 h11
  let N := bankLevel s r
  let good := splitSlope ((by decide : 4∣220).trans dv) ((by decide : 5∣220).trans dv) ((by decide : 11∣220).trans dv)
  let Q (M : Motion N) := if good M.slope ∧ Motion.offsetParity ((by decide : 2∣220).trans dv) M=0 then
    dataWeight s r (fun j => (M.reduce (test_div s r j.1)).fixedCount j.2) else 0
  let P (M : Motion N) := ∏ j : Option s,localWeight s r j (M.reduce (component_div s r j))
  have eq : P=(4:ℝ) • Q := funext (component_weights s r h5 h11)
  have factor : 4*uniform (Motion N) Q=finiteValue s r := by
    change (4:ℝ) • uniform (Motion N) Q=_
    rw [←map_smul,←eq]
    exact weight_product s r A odds
  have law := split_observable_at A dv (testLevel s r) (test_div s r) (dataWeight s r)
  change Tendsto _ atTop (𝓝 (4*uniform (Motion N) Q)) at law
  rw [factor] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => if splitGate p then dataWeight s r
    (fun j => primeRoots (model ℤ (testLevel s r j.1) j.2) p) else 0) 11 _ law
  intro p _ _
  rw [weight_prime]
  by_cases h : splitGate p <;> by_cases k : allTests s r p <;> simp [h,k]

#print axioms bank_mean
end
end Arxiv.«2211.10788».SplitPrimeIndex
