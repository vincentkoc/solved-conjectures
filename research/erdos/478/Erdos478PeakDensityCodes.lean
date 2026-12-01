import Erdos478PrimeTaggedProducts
import Erdos478JacobiWeightEnumeration

/-! For distinct increasing odd prime degrees the product of the available
transposition counts determines the set of odd coordinates. -/
namespace Erdos478.ScalarPeaks
open Finset ParityResolved JacobiClasses
variable {I : Type*} [Fintype I] [LinearOrder I]

def peakCode (k : I → ℕ) (s : I → ℤˣ) : ℕ := ∏ i∈oddSet s,(k i).choose 2

theorem choose_pair_double (n : ℕ) : 2*n.choose 2=(n-1)*n := by
  simpa only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero,
    mul_one,Nat.sub_zero] using (Nat.descFactorial_eq_factorial_mul_choose n 2).symm

theorem peakCode_injective (k : I → ℕ) (pr : ∀ i,(k i).Prime) (odd : ∀ i,2<k i) (inc : StrictMono k) :
    Function.Injective (peakCode k) := by
  have tag (i : I) : k i∣(k i).choose 2 := by
    have h : k i∣2*(k i).choose 2 := choose_pair_double _ ▸ dvd_mul_left _ _
    exact ((pr i).dvd_mul.mp h).resolve_left (fun e ↦ (odd i).not_ge (Nat.le_of_dvd (by decide) e))
  have no (i j : I) (hji : j < i) : ¬k i∣(k j).choose 2 := by
    intro h
    have d : k i∣(k j-1)*k j := (choose_pair_double (k j)) ▸ h.trans (dvd_mul_left _ 2)
    have lt := inc hji
    have pos := odd j
    rcases (pr i).dvd_mul.mp d with e|e
    · have := Nat.le_of_dvd (by omega : 0<k j-1) e
      omega
    · have := Nat.le_of_dvd (by omega : 0<k j) e
      omega
  intro s t eq
  have dec := tagged_products_injective k (fun i ↦ (k i).choose 2) pr
    (fun i ↦ Nat.choose_pos (odd i).le) tag no
  exact (oddSetEquiv I).injective (dec eq)

#print axioms peakCode
#print axioms choose_pair_double
#print axioms peakCode_injective
end Erdos478.ScalarPeaks
