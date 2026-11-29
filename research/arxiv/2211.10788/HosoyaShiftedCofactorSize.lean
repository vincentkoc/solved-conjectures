import HosoyaShiftedFrobeniusCofactor
import HosoyaIndexTailFactors

/-! A shifted cofactor of size m restricts the possible large prime
bases to a finite set whose size grows linearly in the offset and m. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open IndexDivisors Finset

def obstruction (r m : ℕ) := lucasFibonacciSum (r+m)*(conjugateCofactor r m).natAbs

theorem prime_mem_obstruction {q : ℕ} (qp : q.Prime) (away : q≠5) (r m : ℕ)
    (hit : q∣lucasFibonacciSum (r+q*m)) : q∈(obstruction r m).primeFactors := by
  have u (n : ℕ) : 0<lucasFibonacciSum n := by
    unfold lucasFibonacciSum
    have : 0<Nat.fib (n+2) := Nat.fib_pos.mpr (by omega)
    omega
  apply qp.mem_primeFactors _ (Nat.mul_ne_zero (u _).ne' (Int.natAbs_ne_zero.mpr (conjugate_nonzero r m)))
  have z := (ZMod.natCast_eq_zero_iff ..).mpr hit
  rcases shifted_frobenius qp away r m with h|h
  · rw [h] at z
    exact dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff ..).mp z) _
  · rw [h] at z
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z)) _

theorem upper_size (n : ℕ) : lucasFibonacciSum n≤2^(n+3) := by
  unfold lucasFibonacciSum
  have a := fib_le_two_pow n
  have b := fib_le_two_pow (n+2)
  rw [pow_add] at b ⊢
  omega

theorem obstruction_card (r m : ℕ) : (obstruction r m).primeFactors.card ≤ 2*(r+m)+9 := by
  have u : 0<lucasFibonacciSum (r+m) := by
    unfold lucasFibonacciSum
    have : 0<Nat.fib (r+m+2) := Nat.fib_pos.mpr (by omega)
    omega
  have pos : 0<obstruction r m := Nat.mul_pos u (Int.natAbs_pos.mpr (conjugate_nonzero r m))
  have bound : (conjugateCofactor r m).natAbs≤2^(r+m+6) := by
    calc
      _ ≤ lucasFibonacciSum r*Nat.fib (m+1)+lucasFibonacciSum (r+1)*Nat.fib m := by
        simpa [conjugateCofactor,Int.natAbs_mul] using Int.natAbs_sub_le
          ((lucasFibonacciSum r:ℤ)*Nat.fib (m+1)) ((lucasFibonacciSum (r+1):ℤ)*Nat.fib m)
      _ ≤ 2^(r+3)*2^(m+1)+2^(r+1+3)*2^m := Nat.add_le_add
        (Nat.mul_le_mul (upper_size _) (fib_le_two_pow _)) (Nat.mul_le_mul (upper_size _) (fib_le_two_pow _))
      _ ≤ _ := by simp only [pow_add];ring_nf;omega
  have height : obstruction r m≤2^(2*(r+m)+9) :=
    (Nat.mul_le_mul (upper_size _) bound).trans_eq (by rw [←pow_add];congr 1;omega)
  simpa using factor_card_weight (h:=1) pos height _ (Subset.refl _) (fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le)

#print axioms prime_mem_obstruction
#print axioms obstruction_card
end Arxiv.«2211.10788».ShiftedPrimeTails
