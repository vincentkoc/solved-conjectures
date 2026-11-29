import HosoyaSignedFrobenius

/-! A size-controlled, nonzero integer obstruction for every signed shift. -/
namespace Arxiv.«2211.10788».SignedPrimeTails
open CongruenceClosure ShiftedPrimeTails IndexDivisors

private theorem reflected_abs (m : ℕ) : (conjugateCofactor 0 m).natAbs=(signed (-(m:ℤ))).natAbs := by
  simp [conjugate_eq_signed,Int.natAbs_mul,Int.natAbs_pow]

theorem bilateral_height (z : ℤ) : 0<(signed z).natAbs ∧ (signed z).natAbs≤2^(z.natAbs+3) := by
  cases z with
  | ofNat n =>
    change 0<(signed (n:ℤ)).natAbs ∧ (signed (n:ℤ)).natAbs≤2^(n+3)
    rw [signed_nat,Int.natAbs_natCast]
    refine ⟨?_,upper_size n⟩
    have : 0<Nat.fib (n+2) := Nat.fib_pos.mpr (by omega)
    unfold lucasFibonacciSum
    omega
  | negSucc n =>
    let m := n+1
    change 0<(signed (-(m:ℤ))).natAbs ∧ (signed (-(m:ℤ))).natAbs≤2^(m+3)
    rw [←reflected_abs]
    refine ⟨Int.natAbs_pos.mpr (conjugate_nonzero 0 m),?_⟩
    have h := Int.natAbs_sub_le ((lucasFibonacciSum 0:ℤ)*Nat.fib (m+1))
      ((lucasFibonacciSum 1:ℤ)*Nat.fib m)
    change _ ≤ 2^(m+3)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
    change (conjugateCofactor 0 m).natAbs ≤ lucasFibonacciSum 0*Nat.fib (m+1)+lucasFibonacciSum 1*Nat.fib m at h
    have a : lucasFibonacciSum 0=1 := by decide
    have b : lucasFibonacciSum 1=4 := by decide
    rw [a,b,one_mul] at h
    have i := fib_le_two_pow (m+1)
    have j := fib_le_two_pow m
    rw [pow_succ] at i
    rw [pow_add]
    omega

def signedObstruction (z : ℤ) (m : ℕ) := (signed (z+m)).natAbs * (signed (z-m)).natAbs

theorem signed_prime_mem {q : ℕ} (qp : q.Prime) (away : q≠5) (z : ℤ) (m : ℕ)
    (hit : (q:ℤ)∣signed (z+(q*m:ℕ))) : q∈(signedObstruction z m).primeFactors := by
  let _ : Fact q.Prime := ⟨qp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hit
  apply qp.mem_primeFactors _ (Nat.mul_ne_zero (bilateral_height _).1.ne' (bilateral_height _).1.ne')
  rcases signed_frobenius qp away z m with eq|eq
  · rw [eq] at h
    exact dvd_mul_of_dvd_left (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)) _
  · rw [eq] at h
    have v := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp v)) _

theorem signed_obstruction_card (z : ℤ) (m : ℕ) :
    (signedObstruction z m).primeFactors.card≤2*(z.natAbs+m)+6 := by
  have p := bilateral_height (z+m)
  have n := bilateral_height (z-m)
  have h₁ := Int.natAbs_add_le z (m:ℤ)
  have h₂ := Int.natAbs_sub_le z (m:ℤ)
  simp only [Int.natAbs_natCast] at h₁ h₂
  have height : signedObstruction z m≤2^(2*(z.natAbs+m)+6) :=
    (Nat.mul_le_mul p.2 n.2).trans (by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
  simpa [signedObstruction] using factor_card_weight (h:=1) (Nat.mul_pos p.1 n.1) height _ (Finset.Subset.refl _)
    (fun q h => (Nat.mem_primeFactors.mp h).1.two_le)

#print axioms bilateral_height
#print axioms signed_prime_mem
#print axioms signed_obstruction_card
end Arxiv.«2211.10788».SignedPrimeTails
