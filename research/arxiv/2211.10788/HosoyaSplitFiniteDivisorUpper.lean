import HosoyaSplitFiniteDegreeSum
import HosoyaSplitDivisorIndex
import HosoyaOddEulerValues

/-! Each finite split conductor box bounds the ordinary share of prime divisors. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Filter Topology Erdos478 Erdos478.RootMoments Erdos478.GapDensity
open OddHosoyaAction PrimaryObstructions
open scoped Classical
noncomputable section

def splitDivisor (p : ℕ) : Prop :=
  IsSquare (5:ZMod p) ∧ ((∃ n, p∣lucasFibonacciSum n) ∨ ∃ n, p∣lowerNeighborAtAddTwo n)

def sifted (S : Finset Nat.Primes) (k p : ℕ) : Prop := p≤threshold S k ∨ sieveValue S k p=1

theorem finite_share (pit : DegreeOnePrimeIdealTheorem) (S : Finset Nat.Primes) (k : ℕ) :
    Tendsto (share (sifted S k)) atTop (𝓝 (fieldSum S k)) := by
  apply share_of_mean pit
  apply CollisionLaw.mean_of_change (countingAverage pit) (b:=sieveValue S k) (threshold S k) _
    (field_sum_mean S (countingAverage pit) k)
  intro p high hp
  let : Fact p.Prime := ⟨hp⟩
  have neither := Nat.not_le_of_gt high
  by_cases sq : IsSquare (5:ZMod p)
  · obtain ⟨L⟩ := exists_logs ((le_max_left ..).trans_lt high) sq
    rw [sifted,split_box S L high]
    split_ifs <;> simp_all
    omega
  · rw [sifted,nonsplit_box S sq high]
    simp [neither]

theorem divisor_passes (S : Finset Nat.Primes) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (hit : splitDivisor p) : sifted S k p := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases low : p≤threshold S k
  · exact Or.inl low
  have high := Nat.lt_of_not_ge low
  obtain ⟨sq,term⟩ := hit
  have upper : ∃ n, p∣lucasFibonacciSum n := term.elim id (DicksonDivisors.same_prime_support p).mpr
  have big := (le_max_left ..).trans_lt high
  obtain ⟨L⟩ := exists_logs big sq
  have divides := L.divisor_index big upper
  exact Or.inr ((split_box S L high).trans (if_pos (fun _ _ _ h => dvd_trans h divides)))

theorem finite_divisor_upper (pit : DegreeOnePrimeIdealTheorem) (S : Finset Nat.Primes) (k : ℕ)
    {c : ℝ} (bound : fieldSum S k<c) : ∀ᶠ X : ℕ in atTop, share splitDivisor X<c := by
  filter_upwards [(finite_share pit S k).eventually_lt_const bound] with X hX
  exact (share_mono (fun _ hp h => divisor_passes S k hp h) X).trans_lt hX

#print axioms finite_share
#print axioms divisor_passes
#print axioms finite_divisor_upper
end
end Arxiv.«2211.10788».HosoyaSplitDensity
