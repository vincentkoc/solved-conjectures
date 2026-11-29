import Green51OnePointFlatCompletion
import Green51LocalizedOddSumTest

/-! # A geometric insertion criterion for affine three-spaces -/

open Finset Green51TenDimensions Green51SaturationBounds
open scoped Classical Pointwise
namespace Green51FlatDeletions
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem linear_insertion {A : Finset G} (large : 5≤A.card) (free : ¬FlatAt A 0) {x : G} (fresh : x∉A) :
    FlatAt (insert x A) 0 ↔ (representations A 3 x).Nonempty ∨ (representations A 5 x).Nonempty := by
  classical
  have sz := large.trans (card_le_card (subset_insert x A))
  rw [flat_zero,Green51SparseDimensions.linear_three_iff _ sz]
  constructor
  · rintro ⟨T,sub,n,z⟩
    have mem : x∈T := by
      by_contra miss
      apply free
      refine (flat_zero A).mpr ((Green51SparseDimensions.linear_three_iff A large).mpr ⟨T,?_,n,z⟩)
      intro y hy
      exact (mem_insert.mp (sub hy)).resolve_left (fun eq => miss (eq ▸ hy))
    have keep : T.erase x⊆A := by
      intro y hy
      exact (mem_insert.mp (sub (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have h := T.add_sum_erase id mem
    change x+(∑y∈T.erase x,y)=(∑y∈T,y) at h
    have sum := add_left_cancel ((h.trans z).trans (ZModModule.add_self x).symm)
    rcases n with n|n
    · exact Or.inl ⟨T.erase x,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨keep,by rw [card_erase_of_mem mem,n]⟩,sum⟩⟩
    · exact Or.inr ⟨T.erase x,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨keep,by rw [card_erase_of_mem mem,n]⟩,sum⟩⟩
  · have extend {j : ℕ} (hj : j=3 ∨ j=5) (rep : (representations A j x).Nonempty) :
        ∃T⊆insert x A,(T.card=4 ∨ T.card=6) ∧ (∑u∈T,u)=0 := by
      obtain ⟨U,hu⟩:=rep
      obtain ⟨mem,z⟩:=mem_filter.mp hu
      obtain ⟨sub,sz⟩:=mem_powersetCard.mp mem
      have miss : x∉U := fun hx => fresh (sub hx)
      exact ⟨insert x U,insert_subset_insert x sub,by rw [card_insert_of_notMem miss,sz];omega,
        by rw [sum_insert miss,z,ZModModule.add_self]⟩
    exact fun h => h.elim (extend (Or.inl rfl)) (extend (Or.inr rfl))

/-- A failed insertion either introduces a short zero sum or fills the unique hole of an old punctured flat. -/
theorem completion_test {A : Finset G} (large : 5≤A.card) (safe : ¬hasFlat A 3) {x : G} (fresh : x∉A) :
    hasFlat (insert x A) 3 ↔ (representations A 3 x).Nonempty ∨
      (representations A 5 x).Nonempty ∨ ∃y∈A,near A 3 (x+y) := by
  have old : A.Nonempty := card_pos.mp (by omega)
  have lin := linear_insertion large (fun h => safe ⟨0,h⟩) fresh
  by_cases h : FlatAt (insert x A) 0
  · have q := lin.mp h
    exact iff_of_true ⟨0,h⟩ (q.elim Or.inl (Or.inr ∘ Or.inl))
  · have ns := mt lin.mpr h
    rw [one_insertion old h (by decide : 3≤3) safe]
    tauto

end Green51FlatDeletions
#print axioms Green51FlatDeletions.linear_insertion
#print axioms Green51FlatDeletions.completion_test
