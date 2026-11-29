import Mathlib

/-! Fiber capacities for an ordinary two-basis near a prescribed quotient support. -/
namespace Green33ForcedLift
open Finset
open scoped Classical Pointwise
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]

def part (π : G →+ H) (A : Finset G) (z : H) := A.filter fun a => π a=z
def missing (A : Finset G) : Finset G := univ \ (A+A)
def inside (π : G →+ H) (A : Finset G) (S : Finset H) := A.filter fun a => π a∈S

omit [Fintype G] [DecidableEq G] in
theorem part_sum (π : G →+ H) (A : Finset G) : (∑ z : H, (part π A z).card)=A.card := by
  simpa [part] using sum_card_fiberwise_eq_card_filter A (univ : Finset H) π

omit [Fintype G] [DecidableEq G] in
theorem part_subsum {ι : Type*} [Fintype ι] (π : G →+ H) (A : Finset G)
    (f : ι → H) (inj : Function.Injective f) : (∑ i : ι, (part π A (f i)).card) ≤ A.card := by
  classical
  rw [←part_sum π A]
  calc
    _ = ∑ z ∈ univ.image f, (part π A z).card := (sum_image (fun _ _ _ _ eq => inj eq)).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

omit [Fintype H] [DecidableEq G] in
theorem full_fiber (π : G →+ H) (onto : Function.Surjective π) (z : H) :
    (part π univ z).card=(part π univ 0).card := by
  obtain ⟨t,ht⟩ := onto z
  apply card_equiv (Equiv.addLeft (-t))
  intro a
  simp only [part,mem_filter,mem_univ,true_and]
  change π a=z ↔ π (-t+a)=0
  rw [map_add,map_neg,ht]
  constructor
  · rintro rfl; simp
  · intro h
    calc
      π a = z+(-z+π a) := by abel
      _ = z := by rw [h,add_zero]

omit [DecidableEq G] in
theorem fiber_order (π : G →+ H) (onto : Function.Surjective π) :
    Fintype.card G=Fintype.card H*(part π univ 0).card := by
  have h := part_sum π (univ : Finset G)
  simp only [full_fiber π onto, sum_const, card_univ, nsmul_eq_mul] at h
  exact h.symm

theorem discard_bound (A C : Finset G) :
    (missing C).card ≤ (missing A).card+(A\C).card*A.card := by
  have inc : missing C ⊆ missing A ∪ ((A\C)+A) := by
    intro x hx
    by_cases covered : x∈A+A
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp covered
      apply mem_union_right
      by_cases ain : a∈C
      · have bout : b∉C := fun bin => (mem_sdiff.mp hx).2 (add_mem_add ain bin)
        simpa only [add_comm b a] using add_mem_add (mem_sdiff.mpr ⟨hb,bout⟩) ha
      · exact add_mem_add (mem_sdiff.mpr ⟨ha,ain⟩) hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,covered⟩)
  exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_add_le ..) _))

/-- Every sum in the selected quotient row, including diagonals, must use
the given two fibers in one of the two orders. -/
def forced (S : Finset H) (u v : H) : Prop :=
  ∀ a∈S, ∀ b∈S, a+b=u+v → (a=u ∧ b=v) ∨ (a=v ∧ b=u)

omit [Fintype H] in
theorem forced_row (π : G →+ H) (C : Finset G) (S : Finset H) (support : ∀ a∈C, π a∈S)
    (u v : H) (onlyPair : forced S u v) :
    (part π univ (u+v)).card ≤ (part π (missing C) (u+v)).card+
      (part π C u).card*(part π C v).card := by
  have inc : part π univ (u+v) ⊆ part π (missing C) (u+v) ∪ (part π C u+part π C v) := by
    intro x hx
    have row := (mem_filter.mp hx).2
    by_cases hit : x∈C+C
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hit
      rw [map_add] at row
      apply mem_union_right
      rcases onlyPair _ (support a ha) _ (support b hb) row with ⟨l,r⟩|⟨r,l⟩
      · exact add_mem_add (mem_filter.mpr ⟨ha,l⟩) (mem_filter.mpr ⟨hb,r⟩)
      · exact mem_add.mpr ⟨b,mem_filter.mpr ⟨hb,l⟩,a,mem_filter.mpr ⟨ha,r⟩,add_comm b a⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hit⟩,row⟩)
  exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_add_le ..) _))

#print axioms part_sum
#print axioms part_subsum
#print axioms full_fiber
#print axioms fiber_order
#print axioms discard_bound
#print axioms forced_row
end Green33ForcedLift
