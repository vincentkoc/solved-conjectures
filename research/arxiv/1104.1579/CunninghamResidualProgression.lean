import CunninghamPairedFixedDivisor

/-! One reduced progression imposes the exact valuations of the common fixed
divisor at every small prime, including all required prime powers. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
open scoped Classical
noncomputable section

def residual (k p : ℕ) : ℕ := prefixProduct k p / fixedDivisor k

theorem residual_pos (k : ℕ) {p : ℕ} (pos : 0 < p) : 0 < residual k p :=
  Nat.div_pos (Nat.le_of_dvd (prefix_pos k pos) (fixed_dvd k pos)) (fixed_positive _)

theorem reduced_progression (k H : ℕ) : ∃ (W : ℕ) (a : ZMod W), 0 < W ∧ IsUnit a ∧
    (∀ q, q.Prime → H < q → W.Coprime q) ∧
    ∀ p : ℕ, 0 < p → (p : ZMod W)=a → ∀ q ∈ H.primesLE, ¬q ∣ residual k p := by
  classical
  let e (q : ℕ) := q^(exponent k q+1)
  let W := ∏ q∈H.primesLE,e q
  have pos : 0 < W := prod_pos fun q h => pow_pos (Nat.prime_of_mem_primesLE h).pos _
  obtain ⟨b,⟨bp,vals⟩,big⟩ :=
    (prime_seed_minima k H.primesLE (fun q h => Nat.prime_of_mem_primesLE h)).exists_gt H
  have cop {p : ℕ} (pr : p.Prime) (above : H < p) : p.Coprime W := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q h
    have small := Nat.mem_primesLE.mp h
    exact ((Nat.coprime_primes pr small.2).mpr (by omega)).pow_right _
  refine ⟨W,b,pos,(ZMod.isUnit_iff_coprime ..).mpr (cop bp big),fun q pq h => (cop pq h).symm,?_⟩
  intro p pp eq q h div
  have prime := Nat.prime_of_mem_primesLE h
  have cls := ((ZMod.natCast_eq_natCast_iff p b W).mp eq).of_dvd (dvd_prod_of_mem e h)
  have val := valuation_congr prime pp bp.pos cls k (vals q h)
  have excess := prime.factorization_pos_of_dvd (residual_pos k pp).ne' div
  rw [residual,Nat.factorization_div (fixed_dvd k pp),Finsupp.tsub_apply,val,fixed_valuation k prime,
    Nat.sub_self] at excess
  omega

#print axioms reduced_progression
end
end CunninghamChain.PairedFixedDivisor
