import HosoyaIsolatedHeightBound
import Mathlib.NumberTheory.Chebyshev

/-! Short prime inputs carry a small total logarithmic weight of output prime divisors. -/
namespace Arxiv.«2211.10788».IsolatedPrimeDensity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

def factorsAbove (X q : ℕ) : Finset ℕ := (lucasFibonacciSum q).primeFactors.filter (fun p : ℕ => (X:ℝ)<(p:ℝ)^2)
def inputFactors (X Y : ℕ) := Y.primesLE.biUnion (factorsAbove X)

theorem upper_pos (q : ℕ) : 0<lucasFibonacciSum q := by
  have h := Nat.fib_pos.mpr (by omega : 0<q+2)
  unfold lucasFibonacciSum
  omega

theorem factorsAbove_weight {X : ℕ} (xp : 0<X) (q : ℕ) :
    ((factorsAbove X q).card:ℝ)*log X ≤ 2*((q:ℝ)+3)*log 2 := by
  let S : Finset ℕ := factorsAbove X q
  have pr (p : ℕ) (hp : p∈S) := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have bound : ∏ p∈S,p ≤ lucasFibonacciSum q := Nat.le_of_dvd (upper_pos q)
    ((prod_dvd_prod_of_subset S _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))
  have total := log_le_log (Nat.cast_pos (α:=ℝ).mpr (prod_pos (fun p hp => (pr p hp).pos)))
    (Nat.cast_le (α:=ℝ).mpr (bound.trans (upper_height q)))
  simp only [Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat,Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (pr p hp).ne_zero),
    Real.log_pow,Nat.cast_add] at total
  have each (p : ℕ) (hp : p∈S) : log X≤2*log p := by
    have l := log_le_log (Nat.cast_pos.mpr xp) ((mem_filter.mp hp).2.le)
    rwa [Real.log_pow,Nat.cast_ofNat] at l
  have sum := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at sum
  change (S.card:ℝ)*log X ≤ _
  linarith only [sum,total]

theorem inputFactors_weight {X : ℕ} (xp : 0<X) (Y : ℕ) :
    ((inputFactors X Y).card:ℝ)*log X ≤ 2*((Y:ℝ)+3)*Y.primeCounting*log 2 := by
  have logpos : 0≤log (X:ℝ) := log_nonneg (by exact_mod_cast xp)
  have piece (q : ℕ) (hq : q∈Y.primesLE) :
      ((factorsAbove X q).card:ℝ)*log X ≤ 2*((Y:ℝ)+3)*log 2 := by
    apply (factorsAbove_weight xp q).trans
    have le : (q:ℝ)≤Y := by exact_mod_cast Nat.le_of_mem_primesLE hq
    gcongr
  have add := sum_le_sum piece
  simp only [←sum_mul,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting] at add
  have cap : ((inputFactors X Y).card:ℝ)≤∑ q∈Y.primesLE,((factorsAbove X q).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  exact (mul_le_mul_of_nonneg_right cap logpos).trans (add.trans_eq (by ring))

#print axioms factorsAbove_weight
#print axioms inputFactors_weight
end
end Arxiv.«2211.10788».IsolatedPrimeDensity
