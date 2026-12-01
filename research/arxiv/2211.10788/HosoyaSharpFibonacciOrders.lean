import LucasFibonacciPrimePowerLifts

/-! Prime-power orders of the Fibonacci gap factors on an arbitrary positive step. -/

namespace Arxiv.«2211.10788».SparseFactors

theorem rank_specification (m d : ℕ) [NeZero m] :
    0 < fibonacciStepRank m d ∧ m ∣ Nat.fib (d * fibonacciStepRank m d) :=
  Nat.find_spec (p := fun k => 0 < k ∧ m ∣ Nat.fib (d*k)) _

/-- Once a Fibonacci step vanishes modulo the square of a prime, each further
order is exactly the order of the multiplier. This includes the prime two. -/
theorem sharp_order {p j : ℕ} [Fact p.Prime] (hj : 0<j) (deep : p^2 ∣ Nat.fib j)
    {k : ℕ} (hk : 0<k) :
    (Nat.fib (j*k)).factorization p = (Nat.fib j).factorization p + k.factorization p := by
  have hp : p.Prime := Fact.out
  let a := (Nat.fib j).factorization p
  let m := p^a
  let : NeZero m := ⟨(pow_pos hp.pos _).ne'⟩
  have nz := (Nat.fib_pos.mpr hj).ne'
  have nz' := (Nat.fib_pos.mpr (Nat.mul_pos hj hk)).ne'
  have high : p*p∣m := by
    rw [← pow_two]
    exact pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization nz).mp deep)
  have base : m∣Nat.fib j := Nat.ordProj_dvd ..
  have sharp : ¬p*m∣Nat.fib j := by
    simpa [m,a,pow_succ'] using Nat.pow_succ_factorization_not_dvd nz hp
  have test (b : ℕ) : p^(a+b)∣Nat.fib (j*k) ↔ p^b∣k := by
    let : NeZero (p^b*m) := ⟨(Nat.mul_pos (pow_pos hp.pos _) (NeZero.pos m)).ne'⟩
    have h := fibonacciStepRank_dvd_iff (p^b*m) j k
    rw [sharp_step_rank high base sharp] at h
    simpa [pow_add,m,Nat.mul_comm] using h.symm
  have lower := (hp.pow_dvd_iff_le_factorization nz').mp
    ((test (k.factorization p)).mpr (Nat.ordProj_dvd ..))
  have upper : ¬a+(k.factorization p+1)≤(Nat.fib (j*k)).factorization p := fun h =>
    Nat.pow_succ_factorization_not_dvd hk.ne' hp
      ((test _).mp ((hp.pow_dvd_iff_le_factorization nz').mpr h))
  change (Nat.fib (j*k)).factorization p=a+k.factorization p
  omega

/-- The first level only requires the rank at the prime. All levels from the
second onward have a single factorial contribution on multiples of the square rank. -/
theorem step_order_bound {p d j : ℕ} [Fact p.Prime] (hd : 0<d) (hj : 0<j) :
    let r := fibonacciStepRank p d
    let e := fibonacciStepRank (p^2) d
    let a := (Nat.fib (d*e)).factorization p
    (Nat.fib (d*j)).factorization p ≤
      (if r∣j then 1 else 0) + (if e∣j then a + (j/e).factorization p else 0) := by
  dsimp only
  have hp : p.Prime := Fact.out
  let e := fibonacciStepRank (p^2) d
  have he := rank_specification (p^2) d
  have nz := (Nat.fib_pos.mpr (Nat.mul_pos hd hj)).ne'
  by_cases hit : e∣j
  · obtain ⟨k,rfl⟩ := hit
    have hk : 0<k := Nat.pos_of_ne_zero (fun h => by simp_all)
    rw [if_pos (show fibonacciStepRank (p^2) d∣e*k from dvd_mul_right ..)]
    rw [show e*k/e=k from Nat.mul_div_cancel_left k he.1]
    rw [←Nat.mul_assoc,sharp_order (Nat.mul_pos hd he.1) he.2 hk]
    omega
  · rw [if_neg hit]
    by_cases first : fibonacciStepRank p d∣j
    · rw [if_pos first]
      have miss : ¬2≤(Nat.fib (d*j)).factorization p := fun h =>
        hit ((fibonacciStepRank_dvd_iff (p^2) d j).mpr ((hp.pow_dvd_iff_le_factorization nz).mpr h))
      omega
    · rw [if_neg first]
      have miss : ¬1≤(Nat.fib (d*j)).factorization p := by
        intro h
        apply first
        apply (fibonacciStepRank_dvd_iff p d j).mpr
        simpa using (hp.pow_dvd_iff_le_factorization nz (k:=1)).mpr h
      omega

#print axioms rank_specification
#print axioms sharp_order
#print axioms step_order_bound

end Arxiv.«2211.10788».SparseFactors
