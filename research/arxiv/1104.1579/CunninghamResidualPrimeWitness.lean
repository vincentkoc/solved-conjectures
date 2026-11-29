import CunninghamResidualRoots

/-! A forbidden large-prime residue always divides the normalized product. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
open scoped Classical
noncomputable section

theorem residual_dvd_of_blocked {n q p : ℕ} (qp : q.Prime) (odd : 2 < q) (large : n+2 < q)
    (pp : 0 < p) (bad : (p:ZMod q) ∈ blocked n q) : q ∣ residual (n+1) p := by
  classical
  let : Fact q.Prime := ⟨qp⟩
  have two : (2:ZMod q) ≠ 0 := by
    change ((2:ℕ) : ZMod q) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) odd ((ZMod.natCast_eq_zero_iff ..).mp h)
  rw [blocked,dif_pos qp] at bad
  have hit : ∃ i∈range (n+1), q ∣ firstKindTerm p i * secondKindTerm p i := by
    rcases mem_union.mp (mem_erase.mp bad).2 with left|right
    · obtain ⟨i,hi,e⟩ := mem_image.mp left
      refine ⟨i+1,mem_range.mpr (by have := mem_range.mp hi;omega),dvd_mul_of_dvd_left ?_ _⟩
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [first_mod,←e]
      simp [pow_ne_zero _ two]
    · obtain ⟨i,hi,e⟩ := mem_image.mp right
      refine ⟨i+1,mem_range.mpr (by have := mem_range.mp hi;omega),dvd_mul_of_dvd_right ?_ _⟩
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [second_mod pp,←e]
      field_simp [pow_ne_zero _ two]
      ring
  have divides : q ∣ prefixProduct (n+1) p := (qp.prime.dvd_finsetProd_iff _).mpr hit
  have exact := Nat.div_mul_cancel (fixed_dvd (n+1) pp)
  change residual (n+1) p * fixedDivisor (n+1)=prefixProduct (n+1) p at exact
  rw [←exact] at divides
  refine (qp.dvd_mul.mp divides).resolve_right ?_
  intro part
  have pos := qp.factorization_pos_of_dvd (fixed_positive _).ne' part
  rw [fixed_valuation _ qp,exponent_zero_large (by omega)] at pos
  omega

#print axioms residual_dvd_of_blocked
end
end CunninghamChain.PairedFixedDivisor
