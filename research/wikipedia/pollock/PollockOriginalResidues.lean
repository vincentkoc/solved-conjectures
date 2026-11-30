import PollockAllModuli

/-! Two original nonnegative tetrahedral numbers cover every residue class. -/
namespace PollocksConjecture.LocalPairs

open Finset

theorem progression_cast (M k : ℕ) :
    (tetrahedral (6*k+5) : ZMod M)=scaled ((k:ZMod M)+1) := by
  have h := congrArg (fun n : ℕ => (n:ZMod M)) (tetrahedral_progression k)
  push_cast at h
  unfold scaled
  linear_combination h

noncomputable def tetraSeconds (M t : ℕ) : Finset ℕ := by
  classical
  exact (range M).filter fun b => ∃ a < M,
    tetrahedral (6*a+5)+tetrahedral (6*b+5) ≡ t [MOD M]

theorem original_residue_count (M t : ℕ) (pos : 0 < M) :
    M ≤ 5^M.primeFactors.card*(tetraSeconds M t).card := by
  classical
  let : NeZero M := ⟨pos.ne'⟩
  have count : (seconds M (t:ZMod M)).card ≤ (tetraSeconds M t).card := by
    apply card_le_card_of_injOn (fun y : ZMod M => (y-1).val)
    · intro y hy
      obtain ⟨x,h⟩ := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_range.mpr (y-1).val_lt,(x-1).val,(x-1).val_lt,?_⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_add,progression_cast,progression_cast]
      simpa using h
    · intro y _ z _ hz
      exact sub_left_inj.mp (ZMod.val_injective _ hz)
  exact (all_moduli M (t:ZMod M)).trans (Nat.mul_le_mul_left _ count)

theorem two_tetrahedral_residues (M t : ℕ) (pos : 0 < M) :
    ∃ a < M, ∃ b < M, tetrahedral (6*a+5)+tetrahedral (6*b+5) ≡ t [MOD M] := by
  classical
  have count := original_residue_count M t pos
  have nz : (tetraSeconds M t).Nonempty := by
    by_contra! empty
    simp [empty] at count
    omega
  obtain ⟨b,hb⟩ := nz
  obtain ⟨lo,a,ua,r⟩ := mem_filter.mp hb
  exact ⟨a,ua,b,mem_range.mp lo,r⟩

#print axioms PollocksConjecture.LocalPairs.progression_cast
#print axioms PollocksConjecture.LocalPairs.original_residue_count
#print axioms PollocksConjecture.LocalPairs.two_tetrahedral_residues

end PollocksConjecture.LocalPairs
