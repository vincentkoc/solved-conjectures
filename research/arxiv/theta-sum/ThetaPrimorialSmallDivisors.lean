import ThetaShortDivisorEuler
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.Primorial

/-! Products of distinct small primes give a lower obstruction for a uniform short-divisor estimate. -/
namespace Arxiv.«2501.03234».ThetaPrimorialSmallDivisors
open Finset ThetaShortDivisorEuler
noncomputable section

theorem count (y t : ℕ) : (y.primeCounting).choose t≤(divisorsTo (primorial y) (y^t)).card := by
  let P := y.primesLE
  let product (s : Finset ℕ) := ∏ p∈s,p
  have hi {s : Finset ℕ} (hs : s∈P.powersetCard t) : (product s).primeFactors=s :=
    Nat.primeFactors_prod fun p hp => (Nat.mem_primesLE.mp ((mem_powersetCard.mp hs).1 hp)).2
  have h := card_le_card_of_injOn (s:=P.powersetCard t) (t:=divisorsTo (primorial y) (y^t)) product
    (fun s hs => ?_) (fun s hs u hu he => (hi hs).symm.trans ((congrArg Nat.primeFactors he).trans (hi hu)))
  · simpa only [P,card_powersetCard,Nat.primesLE_card_eq_primeCounting] using h
  · obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,primorial_ne_zero _⟩,?_⟩
    · rw [primorial_eq_prod_primesLE]
      exact prod_dvd_prod_of_subset _ _ _ hsub
    · apply (prod_le_prod' (fun p hp => (Nat.mem_primesLE.mp (hsub hp)).1)).trans_eq
      simp [hcard]

theorem choose_lower {m t : ℕ} (ht : 0<t) {z : ℝ} (hz : 1≤z) (hm : 2*(t:ℝ)*z ≤ m) :
    z^t≤(m.choose t:ℝ) := by
  have htp : 0<(t:ℝ) := by exact_mod_cast ht
  have htm : t ≤ m := by
    exact_mod_cast (show (t:ℝ) ≤ m by nlinarith only [hm,mul_le_mul_of_nonneg_left hz htp.le])
  have hc : ((m+1-t:ℕ):ℝ)=(m:ℝ)+1-t := by rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have hl : z*t≤((m+1-t:ℕ):ℝ) := by
    rw [hc];nlinarith only [hm,mul_le_mul_of_nonneg_left hz htp.le]
  refine le_trans ?_ (Nat.pow_le_choose (α:=ℝ) t m)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos t))]
  apply (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le_pow t :
    (t.factorial:ℝ)≤(t:ℝ)^t) (pow_nonneg (by linarith) t)).trans
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hl t

#print axioms count
#print axioms choose_lower
end
end Arxiv.«2501.03234».ThetaPrimorialSmallDivisors
