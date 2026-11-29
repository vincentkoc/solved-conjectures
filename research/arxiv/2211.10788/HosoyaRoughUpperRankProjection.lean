import HosoyaRoughSmoothRanks
import HosoyaPrimeParameterClasses
import HosoyaPrimePowerIndices
import LucasFibonacciPrimeIndices

/-! A prime dividing a value on the return progression gives one forbidden class
at a large prime divisor of its Fibonacci rank. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset

noncomputable def firstHit (M p : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, p∣lucasFibonacciSum (M*t) then Nat.find h else 0

noncomputable def upperBad (z Y R q : ℕ) : Finset (ZMod q) := by
  classical exact (rankCandidates z Y R q).image (fun p => (firstHit (returnStep Y R) p:ZMod q))

/-- A positive-direction hit gives a residue and a prime rank divisor. Keeping the
divisibility in the conclusion also allows reflection of the parameter. -/
theorem upper_rank_projection {z Y R p t : ℕ} [Fact p.Prime] (small : p<Y)
    (six : 6≤R) (level : z<R) (hit : p∣lucasFibonacciSum (returnStep Y R*t)) :
    ∃ q∈rankPrimes R Y, q∣fibonacciStepRank p 1 ∧ (t:ZMod q)∈upperBad z Y R q := by
  classical
  have pr : p.Prime := Fact.out
  let M := returnStep Y R
  let r := fibonacciStepRank p 1
  have hr : 0<r := (IndexDivisors.rank_properties p 1).1
  have rle : r≤p+1 := IndexDivisors.rank_le_prime_add_one 1
  have ht : p∣lucasFibonacciSum (0+1*(M*t)) := by simpa [M] using hit
  have cls (u : ℕ) : p∣lucasFibonacciSum u ↔ u ≡ M*t [MOD r] := by
    simpa using upper_divisor_parameter_class ht u
  have miss : ¬r∣M := by
    intro dv
    have eq := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv t)).symm
    have atZero := (cls 0).mpr eq
    rw [lucas_fibonacci_sum_zero] at atZero
    exact pr.not_dvd_one atZero
  obtain ⟨q,mq,qr,qM⟩ := large_prime_of_missing_rank (by omega : 3≤R) hr (by omega : r≤Y) miss
  obtain ⟨iq,qp⟩ := mem_filter.mp mq
  have : Fact q.Prime := ⟨qp⟩
  have Rq := (mem_Ioc.mp iq).1
  have qle := Nat.le_of_dvd hr qr
  have bigger : 5<p := by omega
  have per := upper_quadratic_field_period pr bigger (M*t)
  have he := (cls (M*t+(p*p-1))).mp ((per.dvd_iff (dvd_refl p)).mpr hit)
  have dq : q∣p*p-1 := qr.trans (Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_left_cancel' (M*t) (by simpa using he)))
  have split : (p-1)*(p+1)=p*p-1 := by
    have hp := pr.one_le
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  rw [←split] at dq
  have cp : p∈rankCandidates z Y R q :=
    mem_shifted_candidates qp.pos (by omega) (by omega : Y/q<Y/q+R+1) pr small (qp.dvd_mul.mp dq)
  have existsHit : ∃ u, p∣lucasFibonacciSum (M*u) := ⟨t,hit⟩
  have hseed : p∣lucasFibonacciSum (M*firstHit M p) := by simp only [firstHit,dif_pos existsHit];exact Nat.find_spec existsHit
  have eq := (ZMod.natCast_eq_natCast_iff ..).mpr (((cls _).mp hseed).of_dvd qr)
  have nz : (M:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff ..).not.mpr qM
  push_cast at eq
  have res : (firstHit M p:ZMod q)=(t:ZMod q) := mul_left_cancel₀ nz eq
  exact ⟨q,mq,qr,mem_image.mpr ⟨p,cp,res⟩⟩

#print axioms upper_rank_projection
end Arxiv.«2211.10788».NeighborRoughGaps
