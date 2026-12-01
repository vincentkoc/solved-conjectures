import Erdos722PrimeDegreeEmbeddings

/-! Realize the scalar subfield for any divisor of a finite field degree. -/
namespace Erdos722.QuadraticCircleRigidity
open SublineEmbeddings
variable {K : Type*} [Field K] [Fintype K]

theorem scalar_at_degree (p : ℕ) [Fact p.Prime] [CharP K p] {d n : ℕ}
    (pos : 0<d) (dv : d∣n) (order : Fintype.card K=p^n) : ∃ E : Subfield K,Nat.card E=p^d := by
  let H := GaloisField p d
  let : Fintype H := Fintype.ofFinite H
  have card : Nat.card H=p^d := GaloisField.card p d pos.ne'
  have number := prime_degree_hom_count (K:=H) (L:=K) p p (by simpa only [Nat.card_eq_fintype_card] using card) order
  rw [if_pos ⟨rfl,dv⟩] at number
  have exists_h : Nonempty (H →+* K) := by
    by_contra empty
    have := not_nonempty_iff.mp empty
    rw [Nat.card_of_isEmpty] at number
    omega
  obtain ⟨h⟩ := exists_h
  exact ⟨h.fieldRange,(Nat.card_congr h.rangeRestrictFieldEquiv.toEquiv).symm.trans card⟩

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.scalar_at_degree
