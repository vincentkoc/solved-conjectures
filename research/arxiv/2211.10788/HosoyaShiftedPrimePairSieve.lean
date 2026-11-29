import CunninghamSelbergSieve

/-! A uniform two-residue upper sieve for primes dividing shifted primes. -/
namespace Arxiv.«2211.10788».RoughReturns
open Finset

def shifted (plus : Bool) (k n : ℕ) : ℕ := if plus then k*n+1 else k*n-1

/-- Count prime q with kq+1 or kq−1 prime, away from the sieve primes.
Only primes dividing k and primes at most four lose a residue. -/
theorem shifted_prime_pair_sieve (plus : Bool) (k z N : ℕ) (hk : 0<k) (hz : 1<z)
    (hy : (z^8)^4 ≤ N) :
    let E := z.primesLE.filter (fun p => p≤4 ∨ p∣k)
    (((range N).filter (fun n => z<n ∧ n.Prime ∧ z<shifted plus k n ∧
      (shifted plus k n).Prime)).card : ℝ)*(Real.log ((z:ℝ)+1))^2 ≤
        6*(∏ p∈E,(1-1/(p:ℝ))⁻¹)^2*N := by
  classical
  let E := z.primesLE.filter (fun p => p≤4 ∨ p∣k)
  let bad (p : ℕ) : ZMod p := if plus then -(k:ZMod p)⁻¹ else (k:ZMod p)⁻¹
  let R (p : ℕ) : Finset (ZMod p) := {0,bad p}
  have info {p : ℕ} (mem : p ∈ z.primesLE \ E) :
      p.Prime ∧ p≤z ∧ 4<p ∧ ¬p∣k := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp mem
    have hn : ¬(p≤4 ∨ p∣k) := fun a => h' (mem_filter.mpr ⟨h,a⟩)
    exact ⟨Nat.prime_of_mem_primesLE h,Nat.le_of_mem_primesLE h,by omega,fun d => hn (Or.inr d)⟩
  apply CunninghamChain.finite_residue_sieve_bound E R _ (by decide) hz (filter_subset ..) _
    (filter_subset ..) _ hy
  · intro p mem
    obtain ⟨hp,_,hbig,hk'⟩ := info mem
    let : Fact p.Prime := ⟨hp⟩
    have kn := (ZMod.natCast_eq_zero_iff k p).not.mpr hk'
    have bne : bad p ≠ 0 := by cases plus <;> simp [bad,kn]
    exact ⟨hbig,by simp [R,bne.symm]⟩
  · intro n hn p mem hr
    obtain ⟨_,hnz,hnp,hsz,hsp⟩ := mem_filter.mp hn
    obtain ⟨hp,hle,hbig,hk'⟩ := info mem
    let : Fact p.Prime := ⟨hp⟩
    have avoid {v : ℕ} (hv : v.Prime) (lt : z<v) : (v:ZMod p)≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq hp hv).mp ((ZMod.natCast_eq_zero_iff ..).mp h)
      omega
    have kn := (ZMod.natCast_eq_zero_iff k p).not.mpr hk'
    have npos : 0<k*n := Nat.mul_pos hk (by omega)
    have e : (n:ZMod p)=bad p := by simpa [R,avoid hnp hnz] using hr
    apply avoid hsp hsz
    cases plus with
    | false =>
      simp only [shifted,Bool.false_eq_true,↓reduceIte,Nat.cast_sub npos,Nat.cast_mul,Nat.cast_one]
      rw [e];simp [bad,kn]
    | true =>
      simp only [shifted,↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      rw [e];simp [bad,kn]

#print axioms shifted_prime_pair_sieve
end Arxiv.«2211.10788».RoughReturns
