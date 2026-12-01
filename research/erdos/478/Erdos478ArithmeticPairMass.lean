import Erdos478InjectiveSampleMixtures
import Erdos478FactorialIndexLossBudget

open Finset

namespace Erdos478.FiberLogSurvival
open Erdos478.BirthdayBounds Erdos478.ModularDecoding

def sampleMass {β : Type*} [DecidableEq β] (V : Finset ℕ) (f : ℕ → β) :=
  pairMass (V.image f) (excess V f)

theorem mass_counts_repeats {β : Type*} [DecidableEq β] (V : Finset ℕ) (f : ℕ → β) :
    sampleMass V f = 2*(repeats V f).card := by
  have sums := agreement_sum V f (V.image f) (fun _ h => mem_image_of_mem f h)
  have eq : V.card + sampleMass V f = (agreement V f).card := by
    rw [←sum_fiber_sizes V f,sampleMass,pairMass,←sum_add_distrib,sums]
    apply sum_congr rfl
    intro y hy
    change (fiber V f y).card + _ = (fiber V f y).card ^ 2
    rw [occupied_card V f hy]
    ring
  rw [agreement_count] at eq
  omega

theorem deficit_twice_le {β : Type*} [DecidableEq β] (V : Finset ℕ) (f : ℕ → β) :
    2*(V.card-(V.image f).card) ≤ sampleMass V f := by
  rw [mass_counts_repeats]
  exact Nat.mul_le_mul_left 2 (loss_le_repeats V f)

def factorialMass (p : ℕ) := sampleMass (Ico 1 p) (fun n => n.factorial % p)

theorem local_pair_mass {p b N : ℕ} (prime : p.Prime) (start : 0 < b) (fit : b+N ≤ p) (pos : 0 < N) :
    sampleMass (Ico b (b+N)) (fun n => n.factorial%p) ≤ 10*N*N.sqrt := by
  rw [mass_counts_repeats]
  have bound := interval_repeats prime start fit pos
  calc
    _ ≤ 2*(5*N*N.sqrt) := Nat.mul_le_mul_left 2 bound
    _ = _ := by ring

theorem factorial_pair_bounds {p : ℕ} (prime : p.Prime) :
    2*((p-1)-((Ico 1 p).image (fun n : ℕ => n.factorial%p)).card) ≤ factorialMass p ∧
    factorialMass p ≤ 10*(p-1)*(p-1).sqrt := by
  have ii : 1+(p-1)=p := by have := prime.two_le;omega
  constructor
  · simpa only [Nat.card_Ico,factorialMass] using deficit_twice_le (Ico 1 p) (fun n => n.factorial%p)
  · simpa only [ii,factorialMass] using local_pair_mass (b := 1) (N := p-1) prime (by decide)
      (by omega) (by have := prime.two_le;omega)

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.mass_counts_repeats
#print axioms Erdos478.FiberLogSurvival.factorial_pair_bounds
