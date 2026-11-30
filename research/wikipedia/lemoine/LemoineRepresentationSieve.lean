import LemoineRepresentationCounts
import research.arxiv.«1104.1579».CunninghamSelbergSieve

/-! # A finite upper sieve for representations with two large primes -/

open Finset
namespace Lemoine.RepresentationCounts

def largeWitnesses (n z : ℕ) := (witnesses n).filter fun q ↦ z<q ∧ z<n-2*q

def excluded (n z : ℕ) := z.primesLE.filter fun p ↦ p ≤ 4 ∨ p ∣ n

noncomputable def inverseFactor (p : ℕ) : ℝ := (1-1/(p:ℝ))⁻¹

theorem finite_upper (n z : ℕ) (hz : 1<z) (size : (z^8)^4 ≤ n+1) :
    ((largeWitnesses n z).card:ℝ)*(Real.log ((z:ℝ)+1))^2 ≤
      6*(∏ p ∈ excluded n z,inverseFactor p)^2*((n:ℝ)+1) := by
  classical
  let bad (p : ℕ) : ZMod p := (n:ZMod p)*(2:ZMod p)⁻¹
  let R (p : ℕ) : Finset (ZMod p) := {0,bad p}
  have info {p : ℕ} (h : p ∈ z.primesLE \ excluded n z) : p.Prime ∧ p≤z ∧ 4<p ∧ ¬p∣n := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    have not' : ¬(p≤4 ∨ p∣n) := fun e ↦ out (mem_filter.mpr ⟨mem,e⟩)
    exact ⟨Nat.prime_of_mem_primesLE mem,Nat.le_of_mem_primesLE mem,by omega,fun dv ↦ not' (.inr dv)⟩
  have regular (p : ℕ) (hp : p.Prime) (large : 4<p) (away : ¬p∣n) :
      (2:ZMod p) ≠ 0 ∧ bad p ≠ 0 := by
    let : Fact p.Prime := ⟨hp⟩
    have two : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h ↦ (Nat.le_of_dvd (by decide) h).not_gt (by omega)
    exact ⟨two,mul_ne_zero ((ZMod.natCast_eq_zero_iff n p).not.mpr away) (inv_ne_zero two)⟩
  have castN : ((n+1:ℕ):ℝ)=(n:ℝ)+1 := by push_cast; rfl
  rw [← castN]
  apply CunninghamChain.finite_residue_sieve_bound (excluded n z) R _ (by decide) hz
    (filter_subset ..) _ ((filter_subset ..).trans (filter_subset ..)) _ size
  · intro p h
    obtain ⟨hp,_,large,away⟩ := info h
    have b := (regular p hp large away).2
    exact ⟨large,by simp [R,b.symm]⟩
  · intro q hq p h hr
    obtain ⟨hw,hqz,hpz⟩ := mem_filter.mp hq
    obtain ⟨_,qp,le,pp⟩ := mem_filter.mp hw
    obtain ⟨hp,pz,large,away⟩ := info h
    let : Fact p.Prime := ⟨hp⟩
    have nonzero {v : ℕ} (pv : v.Prime) (zv : z<v) : (v:ZMod p) ≠ 0 := by
      intro eq
      have e := (Nat.prime_dvd_prime_iff_eq hp pv).mp ((ZMod.natCast_eq_zero_iff ..).mp eq)
      omega
    have e : (q:ZMod p) = bad p := by simpa [R,nonzero qp hqz] using hr
    have twice : (q:ZMod p)*2=n := (eq_div_iff (regular p hp large away).1).mp (by simpa only [bad,div_eq_mul_inv] using e)
    apply nonzero pp hpz
    rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,sub_eq_zero]
    simpa [mul_comm] using twice.symm

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.finite_upper
