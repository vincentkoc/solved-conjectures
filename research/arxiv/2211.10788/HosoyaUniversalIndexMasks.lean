import HosoyaNormCRTProfiles
import HosoyaPairedTorusOrders

/-! A finite residue test for divisor support at represented indices.
Every disagreement forces either a large squared prime or a high power
of a small prime in the order of the Fibonacci torus. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Finset JointCoindexLaw HosoyaCoindexFibres
variable {ι : Type*} (F : (ι → ℕ) → ℕ)

def Occurs (p : ℕ) := ∃ x,p∣lucasFibonacciSum (F x)
def Mask (d p : ℕ) := ∃ n,p∣lucasFibonacciSum n ∧ Represents F d n

theorem occurs_le_mask (d p : ℕ) : Occurs F p → Mask F d p :=
  fun ⟨x,hit⟩ => ⟨F x,hit,x,Nat.ModEq.refl _⟩

theorem mask_progressions {d : ℕ} (dp : 0 < d) (p : ℕ) :
    Mask F d p ↔ ∃ r : Fin d,Represents F d r ∧ ∃ k,p∣lucasFibonacciSum (r.val+d*k) := by
  constructor
  · rintro ⟨n,hit,x,hx⟩
    refine ⟨⟨n%d,Nat.mod_lt _ dp⟩,⟨x,hx.trans (Nat.mod_modEq n d).symm⟩,n/d,?_⟩
    simpa only [Nat.mod_add_div] using hit
  · rintro ⟨r,⟨x,hx⟩,k,hit⟩
    exact ⟨_,hit,x,hx.trans (by simp [Nat.ModEq])⟩

def modulus (L R : ℕ) := L.factorial^R

theorem mask_exact (compat : Compatible F) {p L R : ℕ} [Fact p.Prime] (big : 11 < p)
    (onto : ∀ q : ℕ,q.Prime → L < q → ∀ n,Represents F q n)
    (small : ∀ q : ℕ,q.Prime → q ≤ L → ¬q^(R+1)∣groupSize p)
    (large : ∀ q : ℕ,q.Prime → L < q → ¬q^2∣groupSize p) :
    Mask F (modulus L R) p ↔ Occurs F p := by
  refine ⟨?_,occurs_le_mask F _ _⟩
  rintro ⟨n,hit,hrep⟩
  let z := fibonacciStepRank p 1
  have zp : 0 < z := (SquareSumIndices.rank_bound p 1).1
  have dv : z∣groupSize p := (order_divisors big).2
  have full : Represents F z n := by
    apply (represents_iff_prime_powers F compat zp).mpr
    intro q hq
    have pr := Nat.prime_of_mem_primeFactors hq
    have proj : q^z.factorization q∣groupSize p := (Nat.ordProj_dvd z q).trans dv
    by_cases bounded : q ≤ L
    · have le : z.factorization q ≤ R := by
        by_contra! h
        exact small q pr bounded ((pow_dvd_pow q h).trans proj)
      have incl : q^z.factorization q∣modulus L R :=
        (pow_dvd_pow q le).trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial pr.pos bounded) R)
      exact represents_of_dvd F incl hrep
    · have above : L < q := lt_of_not_ge bounded
      have one : z.factorization q=1 := by
        have nz : z.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
        by_contra h
        exact large q pr above ((pow_dvd_pow q (show 2≤z.factorization q by omega)).trans proj)
      simpa only [one,pow_one] using onto q pr above n
  obtain ⟨x,hx⟩ := full
  have test := upper_divisor_parameter_class (m:=p) (r:=0) (d:=1) (s:=n) (by simpa using hit) (F x)
  exact ⟨x,by simpa only [one_mul,zero_add] using test.mpr hx⟩

#print axioms mask_progressions
#print axioms mask_exact
end Arxiv.«2211.10788».FormIndexSupport
