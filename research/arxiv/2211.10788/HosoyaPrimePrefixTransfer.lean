import HosoyaAbelPrefixWeights
import ThetaNaturalPrimeMeans

/-! Uniform errors in prime logarithmic sums imply ordinary count errors for any selection. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset Real Arxiv.«2501.03234».ThetaPrimeDensity
open scoped Classical
noncomputable section

def primeAtom (P : ℕ → Prop) (n : ℕ) : ℝ := if n.Prime ∧ P n then 1 else 0

def primeLogSum (P : ℕ → Prop) (x : ℕ) := ∑ p ∈ primeSet P x, log p

theorem sum_prime_atoms (P : ℕ → Prop) (x : ℕ) :
    ∑ n ∈ range (x+1),primeAtom P n = ((primeSet P x).card:ℝ) := by
  simp [primeAtom,primeSet,Nat.primesLE_eq_filter_range,filter_filter]

theorem sum_log_atoms (P : ℕ → Prop) (x : ℕ) :
    ∑ n ∈ range (x+1),primeAtom P n*log n = primeLogSum P x := by
  simp only [primeLogSum,primeSet,Nat.primesLE_eq_filter_range,filter_filter,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Prime ∧ P n <;> simp [primeAtom,h]

theorem count_transfer_from_prefixes (P S : ℕ → Prop) (x : ℕ) (D A E : ℝ)
    (bounds : ∀ y ≤ x, |D*primeLogSum P y-A*primeLogSum S y| ≤ E) :
    |D*((primeSet P x).card:ℝ)-A*((primeSet S x).card:ℝ)| ≤ (log 2)⁻¹*E := by
  let g := fun n : ℕ => D*(primeAtom P n*log n)-A*(primeAtom S n*log n)
  have h := abel_prefix_bound reciprocalPrimeWeight g x reciprocal_weight_nonneg
    reciprocal_weight_antitone (E:=E) (fun y yl => by
      simpa only [g,sum_sub_distrib,←mul_sum,sum_log_atoms] using bounds y yl)
  have cancel (B : ℕ→Prop) (i : ℕ) : reciprocalPrimeWeight i*(primeAtom B i*log i) = primeAtom B i := by
    by_cases hit : i.Prime ∧ B i
    · have lp := log_pos (by exact_mod_cast hit.1.one_lt : (1:ℝ) < i)
      simp [reciprocalPrimeWeight,max_eq_left hit.1.two_le,primeAtom,hit,lp.ne']
    · simp [primeAtom,hit]
  have point (i : ℕ) : reciprocalPrimeWeight i*g i=D*primeAtom P i-A*primeAtom S i := by
    dsimp only [g]
    rw [mul_sub,mul_left_comm (reciprocalPrimeWeight i) D,mul_left_comm (reciprocalPrimeWeight i) A,cancel,cancel]
  simp only [point,sum_sub_distrib,←mul_sum,sum_prime_atoms] at h
  exact h

#print axioms count_transfer_from_prefixes
end
end Arxiv.«2211.10788».PrimeRotation
