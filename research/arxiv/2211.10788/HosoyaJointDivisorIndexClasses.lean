import HosoyaIsolatedDivisorIndices

/-! Exact parameter classes for prescribed divisors on finitely many upper diagonals. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset

theorem step_rank_pos (m d : ℕ) [NeZero m] : 0 < fibonacciStepRank m d := by
  unfold fibonacciStepRank
  exact (Nat.find_spec (p:=fun t => 0<t ∧ m ∣ Nat.fib (d*t)) _).1

theorem step_rank_dvd (m d t : ℕ) [NeZero m] :
    fibonacciStepRank m d ∣ t ↔ fibonacciStepRank m 1 ∣ d*t := by
  rw [fibonacciStepRank_dvd_iff,fibonacciStepRank_dvd_iff,one_mul]

private theorem affine_class_forward {m r d s t : ℕ} [NeZero m] (h : s≤t) :
    (r+d*s ≡ r+d*t [MOD fibonacciStepRank m 1]) ↔ s ≡ t [MOD fibonacciStepRank m d] := by
  have le : r+d*s≤r+d*t := by gcongr
  rw [Nat.modEq_iff_dvd' le,Nat.modEq_iff_dvd' h,step_rank_dvd m d (t-s),Nat.add_sub_add_left,Nat.mul_sub]

theorem affine_hit_class {m r d s : ℕ} [NeZero m] (hs : m ∣ lucasFibonacciSum (r+d*s)) (t : ℕ) :
    m ∣ lucasFibonacciSum (r+d*t) ↔ t ≡ s [MOD fibonacciStepRank m d] := by
  rw [hit_class hs]
  rcases le_total t s with h|h
  · exact affine_class_forward h
  · have iff := affine_class_forward (m:=m) (r:=r) (d:=d) h
    exact ⟨fun e => (iff.mp e.symm).symm,fun e => (iff.mpr e.symm).symm⟩

/-- A bank records divisor, intercept and step separately. The positive divisor can be
composite and the step can be zero. -/
structure Test where
  modulus : ℕ+
  start : ℕ
  step : ℕ
  deriving DecidableEq

def Test.hit (i : Test) (t : ℕ) : Prop := i.modulus.val ∣ lucasFibonacciSum (i.start+i.step*t)
noncomputable def Test.period (i : Test) := fibonacciStepRank i.modulus.val i.step

def Joint (S : Finset Test) (t : ℕ) : Prop := ∀ i∈S, i.hit t
noncomputable def jointPeriod (S : Finset Test) := S.lcm Test.period

theorem jointPeriod_pos (S : Finset Test) : 0 < jointPeriod S := by
  classical
  apply Nat.pos_of_ne_zero
  simp [jointPeriod,Finset.lcm_eq_zero_iff,Test.period,(step_rank_pos _ _).ne']

theorem joint_class {S : Finset Test} {s : ℕ} (hs : Joint S s) (t : ℕ) :
    Joint S t ↔ t ≡ s [MOD jointPeriod S] := by
  classical
  have eachTest (i : Test) (mem : i∈S) := affine_hit_class (hs i mem) t
  have iff (a b : ℕ) (le : a ≤ b) :
      (∀ i∈S, a ≡ b [MOD i.period]) ↔ a ≡ b [MOD jointPeriod S] := by
    simp only [Nat.modEq_iff_dvd' le,jointPeriod,Finset.lcm_dvd_iff]
  have all : (∀ i∈S,t ≡ s [MOD i.period]) ↔ t ≡ s [MOD jointPeriod S] := by
    rcases le_total t s with h|h
    · exact iff _ _ h
    · exact ⟨fun e => ((iff _ _ h).mp fun i hi => (e i hi).symm).symm,
        fun e i hi => ((iff _ _ h).mpr e.symm i hi).symm⟩
  exact (show Joint S t ↔ ∀ i∈S,t ≡ s [MOD i.period] from
    ⟨fun h i hi => (eachTest i hi).mp (h i hi), fun h i hi => (eachTest i hi).mpr (h i hi)⟩).trans all

open scoped ArithmeticFunction.Omega

theorem joint_almost_prime {S : Finset Test} {s k : ℕ} (hs : Joint S s) :
    (∀ B : ℕ, ∃ n>B, Nat.IsAlmostPrime k n ∧ Joint S n) ↔ Ω (s.gcd (jointPeriod S))<k := by
  simpa only [joint_class hs] using unbounded_class_iff (s:=s) (k:=k) (jointPeriod_pos S)

#print axioms step_rank_pos
#print axioms step_rank_dvd
#print axioms affine_hit_class
#print axioms jointPeriod_pos
#print axioms joint_class
#print axioms joint_almost_prime
end Arxiv.«2211.10788».AlmostPrimeSupport
