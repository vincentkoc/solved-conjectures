import Green51ShortenedGolayCompletion

/-! # Each of the four forbidden relation sizes is necessary -/

open Finset Green50Downsets Green51SixteenPhysical Green51GolayWitnesses Green51PerfectColumns
namespace Green51SmallCompletion
local notation "V" => Cube 11

private def sizes : Fin 4 → ℕ := ![4,6,10,16]
private def extra : List ℕ := [63,455,729,1246]

private def witness : Fin 4 → Finset V
  | 0 => rows [0,1,2,3]
  | 1 => rows [0,1,2,4,8,15]
  | 2 => rows [0,1,2,4,8,16,32,64,128,255]
  | 3 => rows units ∪ rows extra

private theorem witness_data (i : Fin 4) : (witness i).card=sizes i ∧ syndrome (witness i)=0 := by
  fin_cases i <;> decide +kernel

private theorem sixteen_short {T : Finset V} (sub : T⊆witness 3) (size : T.card=4 ∨ T.card=6) :
    syndrome T ≠ 0 := by
  exact Green51SystematicChecks.no_short_sum 11 units extra (by decide +kernel) (by decide +kernel)
    T sub size

private theorem sixteen_others {T : Finset V} (sub : T⊆witness 3) (size : T.card∈({4,6,10}:Finset ℕ)) :
    syndrome T ≠ 0 := by
  simp only [mem_insert,mem_singleton] at size
  rcases size with four|six|ten
  · exact sixteen_short sub (Or.inl four)
  · exact sixteen_short sub (Or.inr six)
  · intro zero
    have n := (witness_data 3).1
    change (witness 3).card=16 at n
    have complement : ((witness 3)\T).card=6 := by rw [card_sdiff_of_subset sub,n,ten]
    have sum := sum_sdiff sub (f:=id)
    change syndrome ((witness 3)\T)+syndrome T=syndrome (witness 3) at sum
    rw [zero,add_zero,(witness_data 3).2] at sum
    exact sixteen_short sdiff_subset (Or.inr complement) sum

private theorem separate (i j : Fin 4) (ne : i≠j) {T : Finset V} (sub : T⊆witness i)
    (sz : T.card=sizes j) : syndrome T≠0 := by
  by_cases big : i=3
  · subst i
    apply sixteen_others sub
    rw [sz]
    fin_cases j <;> first | decide +kernel | exact (ne rfl).elim
  · have counts : (subsets (witness i) (sizes j)).card=0 := by
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact (big rfl).elim | decide +kernel
    intro z
    have hit : 0 < (subsets (witness i) (sizes j)).card :=
      card_pos.mpr ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩,z⟩⟩
    omega

private theorem index_of_size {k : ℕ} (h : k∈({4,6,10,16}:Finset ℕ)) : ∃i,sizes i=k := by
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

/-- A minimal obstruction means every proper subset has a completion. -/
def MinimalObstruction (A : Finset V) : Prop := ¬ Fits A ∧ ∀ B ⊂ A, Fits B

/-- The minimal obstructions have exactly four sizes, and each size occurs. -/
theorem minimal_obstruction_sizes (k : ℕ) :
    (∃A : Finset V,A.card=k ∧ MinimalObstruction A) ↔ k∈({4,6,10,16}:Finset ℕ) := by
  constructor
  · rintro ⟨A,rfl,bad,minimal⟩
    by_contra missing
    apply bad
    apply (extension_iff A).mpr
    intro T sub c z
    have ne : T≠A := fun eq => missing (eq ▸ c)
    have small := fits_clean (minimal T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩))
    exact small T Subset.rfl c z
  · intro h
    obtain ⟨i,rfl⟩ := index_of_size h
    obtain ⟨size,zero⟩ := witness_data i
    refine ⟨witness i,size,fun fit => fits_clean fit _ Subset.rfl (size.symm ▸ h) zero,?_⟩
    intro B proper
    apply (extension_iff B).mpr
    intro T sub c
    obtain ⟨j,hj⟩ := index_of_size c
    have lt := (card_le_card sub).trans_lt (card_lt_card proper)
    have ne : i≠j := by intro eq; rw [←eq,←size] at hj; omega
    exact separate i j ne (sub.trans (le_of_lt proper)) hj.symm

end Green51SmallCompletion
#print axioms Green51SmallCompletion.minimal_obstruction_sizes
