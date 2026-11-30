import AliquotQuadraticEdge
import FormalConjectures.Wikipedia.TwinPrimes

/-! Infinite attainment of the extreme layer and the canonical twin-prime problem. -/
namespace UntouchableNumber.InverseEdge

theorem twin_primes_iff_outer : (type_of% @TwinPrimes.twin_primes) ↔
    {a : ℕ | IsGreatest {n : ℕ | aliquot n=2*a+1} (a^2-1)}.Infinite := by
  simp only [← Nat.prime_iff]
  rw [Set.infinite_iff_exists_gt,Set.infinite_iff_exists_gt]
  constructor
  · intro all B
    obtain ⟨p,hp,large⟩ := all (max B 10)
    have pb := (le_max_left B 10).trans_lt large
    have big := (le_max_right B 10).trans_lt large
    refine ⟨p+1,(outer_attained (by omega)).2 ?_,by omega⟩
    simpa using hp
  · intro all B
    obtain ⟨a,hit,large⟩ := all (max (B+1) 10)
    have big := (le_max_right (B+1) 10).trans_lt large
    have far := (le_max_left (B+1) 10).trans_lt large
    obtain ⟨p,q⟩ := (outer_attained big.le).1 hit
    refine ⟨a-1,⟨p,?_⟩,by omega⟩
    rwa [show a-1+2=a+1 by omega]

#print axioms UntouchableNumber.InverseEdge.twin_primes_iff_outer

end UntouchableNumber.InverseEdge
