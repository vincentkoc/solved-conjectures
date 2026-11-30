import FormalConjectures.Wikipedia.EllipticDivisibilitySequence

/-! Primitive divisors at distinct positive divisors of an index give distinct prime factors
of the corresponding term. -/

open Finset

namespace EllipticDivisibilitySequence.PrimitiveFactorCount

/-- Divisors of the index at which a new prime first divides the sequence. -/
noncomputable def primitiveIndices (W : ℤ → ℤ) (n : ℕ) : Finset ℕ := by
  classical
  exact n.divisors.filter (HasPrimitivePrimeDivisor W)

/-- The bound uses the divisibility-sequence property from the pinned predicate. -/
theorem primitive_count (W : ℤ → ℤ) (hW : IsDvdSequence W) (n : ℕ) (hn : W n ≠ 0) :
    (primitiveIndices W n).card ≤ (W n).natAbs.primeFactors.card := by
  classical
  let f := fun d : ℕ => if h : HasPrimitivePrimeDivisor W d then h.choose else 0
  have cert {d : ℕ} (hd : d ∈ primitiveIndices W n) : IsPrimitivePrimeDivisor W d (f d) := by
    obtain ⟨_, h⟩ := mem_filter.mp hd
    simpa [f, dif_pos h] using h.choose_spec
  apply card_le_card_of_injOn f
  · intro d hd
    have h := cert hd
    have hdn := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    exact Nat.mem_primeFactors.mpr ⟨h.prime, Int.natCast_dvd.mp
      (h.dvd.trans (hW _ _ (by exact_mod_cast hdn))), Int.natAbs_ne_zero.mpr hn⟩
  · intro a ha b hb hab
    have pa := Nat.pos_of_mem_divisors (mem_filter.mp ha).1
    have pb := Nat.pos_of_mem_divisors (mem_filter.mp hb).1
    rcases lt_trichotomy a b with h | h | h
    · exact ((IsPrimitivePrimeDivisor.ne_of_lt pa h (cert ha) (cert hb)) hab).elim
    · exact h
    · exact ((IsPrimitivePrimeDivisor.ne_of_lt pb h (cert hb) (cert ha)) hab.symm).elim

/-- If all indices from `B` on have primitive prime divisors, at most `B` divisors of
any index can be omitted in the prime-factor count. -/
theorem divisor_count (W : ℤ → ℤ) (hW : IsDvdSequence W) {B : ℕ}
    (hB : ∀ d ≥ B, HasPrimitivePrimeDivisor W d) (n : ℕ) (hn : W n ≠ 0) :
    n.divisors.card ≤ (W n).natAbs.primeFactors.card + B := by
  classical
  have cover : n.divisors ⊆ primitiveIndices W n ∪ range B := by
    intro d hd
    by_cases h : B ≤ d
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hB d h⟩)
    · exact mem_union_right _ (mem_range.mpr (lt_of_not_ge h))
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by simpa using Nat.add_le_add_right (primitive_count W hW n hn) B

#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.primitive_count
#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.divisor_count

end EllipticDivisibilitySequence.PrimitiveFactorCount
