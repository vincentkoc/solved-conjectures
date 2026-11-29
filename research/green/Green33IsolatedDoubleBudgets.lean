import Green33ForcedDiagonalFibers

/-! Exact transfer of the minimum ordinary basis size for supports whose
diagonal quotient sums isolate individual labels. -/
namespace Green33DiagonalLift
open Finset Green33ForcedLift
open scoped Classical Pointwise
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]

def isolatedDoubles (S : Finset H) : Prop := ∀ c∈S, forced S c c

theorem diagonal_budget (π : G →+ H) (onto : Function.Surjective π) (S : Finset H)
    (cover : S+S=univ) (isolated : isolatedDoubles S) (k : ℕ) :
    (∃ A : Finset G, A+A=univ ∧ (∀ a∈A, π a∈S) ∧ A.card≤k) ↔
      ∃ B : Finset π.ker, B+B=univ ∧ S.card*B.card≤k := by
  constructor
  · rintro ⟨A,full,support,small⟩
    choose rep sectionEq using onto
    have nonempty : S.Nonempty := by
      have hz : (0:H)∈S+S := by rw [cover];exact mem_univ _
      obtain ⟨a,ha,_⟩ := mem_add.mp hz
      exact ⟨a,ha⟩
    obtain ⟨z,hz,least⟩ := S.exists_min_image (fun s => (slice π A (rep s)).card) nonempty
    let B := slice π A (rep z)
    have single : forced S (π (rep z)) (π (rep z)) := by rw [sectionEq];exact isolated z hz
    refine ⟨B,forced_diagonal_covers π A S _ full support single,?_⟩
    calc
      S.card*B.card = ∑ _ ∈ S, B.card := by simp
      _ ≤ ∑ i ∈ S, (part π A i).card := by
        apply sum_le_sum
        intro i hi
        simpa only [B,slice_card,sectionEq] using least i hi
      _ ≤ ∑ i : H, (part π A i).card := sum_le_sum_of_subset (subset_univ _)
      _ = A.card := part_sum π A
      _ ≤ k := small
  · rintro ⟨B,full,small⟩
    obtain ⟨A,sum,support,card⟩ := copy_kernel_basis π onto S cover B full
    exact ⟨A,sum,support,card.trans_le small⟩

theorem diagonal_optimum (π : G →+ H) (onto : Function.Surjective π) (S : Finset H)
    (cover : S+S=univ) (isolated : isolatedDoubles S) (B : Finset π.ker) (full : B+B=univ)
    (optimal : ∀ D : Finset π.ker, D+D=univ → B.card≤D.card) :
    ∃ A : Finset G, A+A=univ ∧ (∀ a∈A, π a∈S) ∧ A.card=S.card*B.card ∧
      ∀ D : Finset G, D+D=univ → (∀ a∈D, π a∈S) → A.card≤D.card := by
  obtain ⟨A,sum,support,size⟩ := copy_kernel_basis π onto S cover B full
  refine ⟨A,sum,support,size,?_⟩
  intro D covers contained
  obtain ⟨F,good,small⟩ := (diagonal_budget π onto S cover isolated D.card).mp ⟨D,covers,contained,le_rfl⟩
  exact size.trans_le ((Nat.mul_le_mul_left _ (optimal F good)).trans small)

#print axioms diagonal_budget
#print axioms diagonal_optimum
end Green33DiagonalLift
