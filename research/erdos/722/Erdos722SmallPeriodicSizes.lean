import Erdos722PrimePeriodicSubsets

/-! For odd cyclic order, a nonempty subset with at most five elements
can have a nontrivial period only at sizes three and five. -/
namespace Erdos722.CyclicPacking
open Equiv Finset
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N]

theorem small_periodic_sizes (odd : Odd N) {A : Finset (ZMod N)} (non : A.Nonempty) (bound : A.card≤5)
    {d : ZMod N} (nz : d≠0) (stable : A.map (turn (Equiv.refl _) d).toEmbedding=A) :
    (A.card=3 ∧ A∈torsionRows 3) ∨ (A.card=5 ∧ A∈torsionRows 5) := by
  have cardD := order_dvd_invariant_card (Equiv.refl _) d A stable
  have groupD : addOrderOf d∣N := by simpa using addOrderOf_dvd_card (x:=d)
  have positive := card_pos.mpr non
  have ord := addOrderOf_pos d
  have n1 : addOrderOf d≠1 := fun h => nz (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have le := (Nat.le_of_dvd positive cardD).trans bound
  obtain ⟨u,eq⟩ := odd
  have cases : A.card=3 ∨ A.card=5 := by
    generalize ho : addOrderOf d=o at *
    interval_cases o <;> omega
  rcases cases with h|h
  · exact Or.inl ⟨h,prime_periodic_mem_torsion (by decide) A h nz stable⟩
  · exact Or.inr ⟨h,prime_periodic_mem_torsion (by decide) A h nz stable⟩

#print axioms small_periodic_sizes
end
end Erdos722.CyclicPacking
