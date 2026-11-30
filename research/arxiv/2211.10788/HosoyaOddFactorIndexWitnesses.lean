import HosoyaOddRankReaderLaw
import HosoyaPrimeModulusIndexReading
import HosoyaAlmostPrimeParameters

/-! Recovery of a signed index divisor at one prime and reconstruction with a spare factor. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open CongruenceClosure AlmostPrimeClosure PrimeIndexSeparation
open scoped ArithmeticFunction.Omega

theorem reader_for_signed_index {w : ℤ} (odd : Odd w) (B : ℕ) :
    ∃ p>B, p.Prime ∧ ∀ n : ℕ, Odd n → (lucasFibonacciSum n:ZMod p)=signed w → w.natAbs∣n := by
  have oa : Odd w.natAbs := by
    rcases Int.natAbs_eq w with h|h
    · exact_mod_cast h ▸ odd
    · have eq : (w.natAbs:ℤ)= -w := by omega
      exact_mod_cast eq ▸ odd.neg
  obtain ⟨p,big,pr,large,split,ns,div⟩ := unbounded_readers oa B
  let : Fact p.Prime := ⟨pr⟩
  exact ⟨p,big,pr,signed_divisor_of_read oa odd (by simp) (fun _ _ => read_class_of_rank large split ns div)⟩

theorem spare_factor_hit {w : ℤ} (ow : Odd w) {k : ℕ} (budget : Ω w.natAbs<k)
    {y : ℕ} (val : signed w=y) (M : ℕ) (mp : 0<M) (B : ℕ) :
    ∃ n>B, Odd n ∧ Nat.IsAlmostPrime k n ∧ lucasFibonacciSum n ≡ y [MOD M] := by
  let : NeZero M := ⟨mp.ne'⟩
  obtain ⟨T,tp,period⟩ := signed_forward_period M w
  have nz : w≠0 := fun zero => by simp [zero] at ow
  obtain ⟨n,large,weight,cl⟩ := large_almost_prime_congruent nz budget (Nat.mul_pos (by decide : 0<2) tp) (max B w.natAbs)
  have parity : (n:ℤ) ≡ w [ZMOD 2] := cl.of_dvd (by exact_mod_cast (dvd_mul_right 2 T))
  have odd : Odd n := by
    obtain ⟨v,e⟩ := ow
    change (n:ℤ)%2=w%2 at parity
    rw [Nat.odd_iff]
    omega
  have modT : (n:ℤ) ≡ w [ZMOD T] := cl.of_dvd (by exact_mod_cast (dvd_mul_left T 2))
  have eq := period n (by omega) modT
  rw [signed_nat,val] at eq
  exact ⟨n,by omega,odd,weight,(ZMod.natCast_eq_natCast_iff ..).mp (by exact_mod_cast eq)⟩

#print axioms reader_for_signed_index
#print axioms spare_factor_hit
end Arxiv.«2211.10788».OddIndexReaders
